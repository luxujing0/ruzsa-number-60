"""Build the selected Lean 4.35.0 upstream modules, using cached Mathlib oleans."""
import argparse, hashlib, os, sys, json, time, re, subprocess
import ctypes, shutil
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from graphlib import TopologicalSorter
from functools import lru_cache

ROOT=Path(__file__).resolve().parent
BUILD=ROOT/'compiled'
LOGS=ROOT/'logs'
ENV=os.environ.copy()
ENV['LEAN_PATH']=str(BUILD)+os.pathsep+ENV.get('LEAN_PATH','')
GRAPH=json.loads((ROOT/'graph.json').read_text(encoding='utf8'))
DEPS={k:sorted(set(d for d in v['imports'] if d in GRAPH)) for k,v in GRAPH.items()}
order=list(TopologicalSorter(DEPS).static_order())
DEPTH={k:1 for k in order}
for k in reversed(order):
    for d in DEPS[k]:DEPTH[d]=max(DEPTH[d],DEPTH[k]+1)

def free_mb():
    if os.name != 'nt':
        return 1 << 40
    class Memory(ctypes.Structure):
        _fields_=[('length',ctypes.c_uint32),('load',ctypes.c_uint32),
                  ('physical',ctypes.c_uint64),('free',ctypes.c_uint64),
                  ('unused',ctypes.c_uint64*5)]
    status=Memory()
    status.length=ctypes.sizeof(status)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
        raise OSError('GlobalMemoryStatusEx failed')
    return status.free//(1024*1024)

def flags(k):
    if GRAPH[k]['home']=='grh':
        return ['--tstack=400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-DmaxHeartbeats=4000000']
    if k.startswith('PrimeNumberTheoremAnd.'):
        return ['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dpp.unicode.fun=true','-Dpp.proofs.withType=false']
    return ['-DautoImplicit=false']
def run_one(k,threads):
    start=time.monotonic()
    path=k.replace('.','/')
    src=ROOT/GRAPH[k]['home']
    out=BUILD/(path+'.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    cmd=['lean',f'-j{threads}',*flags(k),'-o',str(out),path+'.lean']
    log=LOGS/(k+'.txt')
    with log.open('wb') as f:
        proc=subprocess.run(cmd,cwd=src,env=ENV,stdout=f,stderr=subprocess.STDOUT)
    result=log.read_text(encoding='utf8',errors='replace')
    if proc.returncode or not out.exists() or 'declaration uses `sorry`' in result:
        raise RuntimeError(f'{k} returned {proc.returncode}\n'+result[:2400])
    return time.monotonic()-start, result.count('warning:')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--live-jobs',type=Path,help='Optional text file with the current concurrency limit')
    ap.add_argument('--threads',type=int,default=2)
    ap.add_argument('--from-scratch',action='store_true')
    ap.add_argument('--plan',action='store_true')
    ap.add_argument('--select',choices=['main','sch','all'],default='all')
    ap.add_argument('--max',type=int,default=10000)
    ap.add_argument('--reserve-mb',type=int,default=5500)
    ap.add_argument('--job-mb',type=int,default=3800)
    a=ap.parse_args()
    BUILD.mkdir(exist_ok=True)
    LOGS.mkdir(exist_ok=True)
    print('Modules',len(order),'critical path',max(DEPTH.values()),'roots',sum(not DEPS[x] for x in order))
    print('critical starting set',sorted([(DEPTH[k],k) for k in order if not DEPS[k]],reverse=True)[:4],flush=True)
    if a.plan:return
    v=subprocess.check_output(['lean','--version'],env=ENV).decode().strip()
    print(v,flush=True)
    if 'version 4.35.0' not in v or 'eb6cafb' not in v:raise RuntimeError('Unexpected Lean version')
    revs={}
    for k in order:
        p=ROOT/GRAPH[k]['home']/(k.replace('.','/')+'.lean')
        digest=hashlib.sha256(p.read_bytes()).hexdigest()
        if digest!=GRAPH[k]['sha']:raise RuntimeError('Unexpected source content '+k)
        revs[k]=hashlib.sha256((digest+v+repr(flags(k))+''.join(revs[i] for i in DEPS[k])).encode()).hexdigest()
    todo=set(k for k in order if a.select=='all' or GRAPH[k]['home']==('grh' if a.select=='main' else 'sch'))
    finished=set()
    start=time.monotonic()
    if not a.from_scratch:
        for k in order:
            if k not in todo:continue
            receipt=LOGS/(k+'.ok')
            out=BUILD/(k.replace('.','/')+'.olean')
            if (set(DEPS[k])<=finished and out.is_file() and receipt.exists()
                    and receipt.read_text()==revs[k]+' '+hashlib.sha256(out.read_bytes()).hexdigest()):
                finished.add(k)
        todo-=finished
    n=len(todo)+len(finished)
    print('resume',len(finished),'pending',len(todo),'max jobs',a.jobs,flush=True)
    running={};errors={};launched=0
    with ThreadPoolExecutor(max_workers=max(a.jobs,3) if a.live_jobs else a.jobs) as pool:
        while todo or running:
            limit=a.jobs
            if a.live_jobs and a.live_jobs.is_file():
                raw=a.live_jobs.read_text(encoding='ascii').strip()
                if raw.isdigit():limit=min(max(a.jobs,3),int(raw))
            ready=sorted((k for k in todo if set(DEPS[k])<=finished),key=lambda k:(-DEPTH[k],k))
            if shutil.disk_usage(ROOT).free < 11*1024**3:
                raise OSError('Disk reservation reached, pause the build')
            available=free_mb()
            if ready and not running and launched<a.max and (not limit or available<a.reserve_mb+a.job_mb):
                print('holding launches for memory, free MiB',available,flush=True)
                time.sleep(20)
                continue
            for k in ready:
                if len(running)>=limit or launched>=a.max:break
                if available < a.reserve_mb+a.job_mb:break
                todo.remove(k)
                running[pool.submit(run_one,k,a.threads)]=k
                launched+=1
                available-=a.job_mb
            if not running:break
            done,_=wait(running,return_when=FIRST_COMPLETED)
            for task in done:
                k=running.pop(task)
                try:
                    t,w=task.result()
                except Exception as ex:
                    errors[k]=str(ex)
                    print('FAILED',str(ex),flush=True)
                    if len(errors)>=4:raise
                else:
                    out=BUILD/(k.replace('.','/')+'.olean')
                    (LOGS/(k+'.ok')).write_text(revs[k]+' '+hashlib.sha256(out.read_bytes()).hexdigest())
                    finished.add(k)
                    print(f'{len(finished)}/{n} {time.monotonic()-start:.0f}s {k} {t:.1f}s warnings={w}',flush=True)
    print('built',len(finished),'errors',list(errors),'unresolved',len(todo),flush=True)
    if errors or (todo and launched<a.max):sys.exit(1)
if __name__=='__main__':main()

