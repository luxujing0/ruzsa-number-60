"""Rebuild the exact Mathlib cache manifest and unpack official .ltar files.
Run in prime/windows after dot-sourcing env.ps1. No global Lean configuration needed.
"""
import hashlib, json, os, requests, sys, subprocess as sp, threading, time, re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor as Pool, as_completed

base=Path(__file__).resolve().parent
os.chdir(base)
root=base/'ml'
cache=base/'cache'
tools=base/'tools'
bats=root/'.lake/packages/batteries'
lean=base/'lean-4.35.0-windows/bin/lean.exe'
leantar=lean.with_name('leantar.exe')
for p in [cache,tools,base/'temp']:p.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=str(tools)+';'+env['LEAN_PATH']
env['MATHLIB_CACHE_DIR']=str(cache)
env['TMP']=env['TEMP']=str(base/'temp')
def cmd(args,folder=root,**kw):
    return sp.run([str(a) for a in args],cwd=folder,check=True,env=env,**kw)
def hashes(mods):
    for source,folder in [('Batteries/Tactic/OpenPrivate',bats),
                          ('Cache/Lean',root),('Cache/IO',root),('Cache/Hashing',root)]:
        target=tools/(source+'.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        if target.exists() and target.stat().st_mtime>(folder/(source+'.lean')).stat().st_mtime:continue
        print('bootstrapping',source,flush=True)
        cmd([lean,'-o',target,source+'.lean'],folder)
    print('computing pinned module hashes',mods,flush=True)
    out=cmd([lean,'--run',tools/'HashList.lean',*mods],stdout=sp.PIPE).stdout.decode('utf8')
    if 'Warning:' in out:print('warnings',out[:500],flush=True)
    rows=[line.split() for line in out.splitlines() if re.fullmatch(r'[0-9a-fA-F]{16}\.ltar \S+',line)]
    if not rows:raise ValueError(('no hashes',out[:400]))
    return rows

def check_manifest(rows):
    pins=json.loads((base/'versions.json').read_text(encoding='utf8'))
    data=''.join(sorted(f'{f} {m}\n' for f,m in rows)).encode('utf8')
    digest=hashlib.sha256(data).hexdigest()
    if len(rows)!=pins['manifest_modules'] or digest!=pins['manifest_sorted_lf_sha256']:
        raise ValueError(('unexpected Mathlib cache manifest',len(rows),digest))
    print('Verified Mathlib cache keys',len(rows),digest,flush=True)

mirrors=['https://lakecache.blob.core.windows.net/mathlib4-master/f/',
         'https://cache.mathlib.org/mathlib4-master/f/']
local=threading.local()
def fetch(row):
    f,m=row
    dest=cache/f
    if dest.is_file() and dest.stat().st_size>12:
        with dest.open('rb') as src:
            if src.read(3)==b'LTR':return dest
    if not hasattr(local,'s'):local.s=requests.Session()
    errors=[]
    for j in range(7):
        try:
            with local.s.get(mirrors[j%2]+f,timeout=(10,45),stream=True) as r:
                if r.status_code==404:
                    errors.append(404)
                    if errors.count(404)>1:break
                    continue
                r.raise_for_status()
                data=r.content
                if len(data)<12 or data[:3]!=b'LTR':raise ValueError(data[:28])
                dest.write_bytes(data)
                return dest
        except Exception as exc:
            errors.append(str(exc)[:120])
            if j>0:time.sleep(min(10,j))
    print('missing',m,f,errors[:2],flush=True)
    return None
def unpack(files):
    for i in range(0,len(files),128):
        batch=files[i:i+128]
        print('unpacking',i,len(files),flush=True)
        cmd([leantar,'-x',*['../cache/'+p.name for p in batch]])
def run():
    if '--reuse' in sys.argv:
        rows=[line.split() for line in Path('hashes.txt').read_text(encoding='utf8').splitlines()]
        check_manifest(rows)
    else:
        mods=[a for a in sys.argv[1:] if not a.startswith('--')] or ['Mathlib']
        rows=hashes(mods)
        if mods==['Mathlib']:check_manifest(rows)
        Path('hashes.txt').write_text(''.join(f'{f} {m}\n' for f,m in rows),encoding='utf8')
    print('manifest',len(rows),flush=True)
    if '--hash' in sys.argv:return
    probe=[e for e in rows if e[1] in ('Mathlib','Mathlib.Init','Mathlib.Data.Nat.Basic','Batteries.Tactic.OpenPrivate')]
    if not probe:probe=rows[:2]
    with Pool(4) as pool:
        results=list(pool.map(fetch,probe))
        print('probe',[(m,p.stat().st_size if p else None) for (f,m),p in zip(probe,results)],flush=True)
        if not any(results):raise ValueError('no cache hits')
    if '--probe' in sys.argv:return
    files=[]; missing=[]
    with Pool(int(os.getenv('CACHE_JOBS','18'))) as pool:
        jobs={pool.submit(fetch,row):row for row in rows}
        for count,job in enumerate(as_completed(jobs),1):
            p=job.result()
            if p is None:missing.append(jobs[job])
            else:files.append(p)
            if count%100==0:
                print('downloaded',len(files),'/',count,'of',len(rows),flush=True)
    Path('missing.txt').write_text(''.join(f'{f} {m}\n' for f,m in missing),encoding='utf8')
    print('ready',len(files),'/',len(rows),flush=True)
    if '--download' not in sys.argv:unpack(files)
    if missing:raise ValueError(f'{len(missing)} cache files missing')
    print('done',len(files),flush=True)
if __name__=='__main__':run()

