"""Fetch the pinned Windows Lean compiler and Mathlib sources locally."""
import hashlib, json, os, requests, shutil, subprocess, threading, time, zipfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor as Pool

HERE=Path(__file__).resolve().parent
os.chdir(HERE)
for folder in ('temp','cache','tools'):Path(folder).mkdir(exist_ok=True)
PINS=json.loads(Path('versions.json').read_text(encoding='utf8'))['source_commits']
ML_REV='56a005855ea17e0b0958f73ec801ae140b0a1679'
VERSION='4.35.0'
ARCHIVE=Path(f'lean-{VERSION}-windows.tar.zst')
LEAN_DIR=Path(f'lean-{VERSION}-windows')
URL=f'https://github.com/leanprover/lean4/releases/download/v{VERSION}/{ARCHIVE.name}'
SHA='893fde3f52b48c647e3edcf33844cbb61f8ef70fcd88e0536bfc83f29844081e'
LENGTH=622724192
CHUNK=4*1024*1024
local=threading.local()
def fetch(url, span=None):
    if not hasattr(local,'session'):local.session=requests.Session()
    headers={'Accept-Encoding':'identity'}
    if span:
        a,b=span
        headers['Range']=f'bytes={a}-{b}'
    for i in range(10):
        try:
            with local.session.get(url,headers=headers,timeout=(12,45),stream=True) as r:
                r.raise_for_status()
                if span:
                    if r.status_code!=206 or r.headers.get('Content-Range')!=f'bytes {a}-{b}/{LENGTH}':
                        raise ValueError((r.status_code,r.headers.get('Content-Range')))
                data=r.content
                if span and len(data)!=b-a+1:raise ValueError(len(data))
                return data
        except Exception as e:
            print('retry',span or url[:65],i,type(e).__name__,flush=True)
            if i==9:raise
            time.sleep(min(10,2+i))
def chunk(a):
    b=min(LENGTH,a+CHUNK)-1
    f=Path('parts')/f'{a//CHUNK:03d}'
    if not (f.exists() and f.stat().st_size==b-a+1):
        data=fetch(URL,(a,b))
        f.write_bytes(data)
        print('part',f.name,flush=True)
    return f
def lean():
    if not ARCHIVE.exists():
        Path('parts').mkdir(exist_ok=True)
        with Pool(14) as pool:
            paths=list(pool.map(chunk,range(0,LENGTH,CHUNK)))
        with open(ARCHIVE,'wb') as out:
            for p in paths:
                with p.open('rb') as src:shutil.copyfileobj(src,out)
    with ARCHIVE.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    if digest!=SHA:raise ValueError(('bad SHA256',digest))
    print('verified',digest,flush=True)
    if not (LEAN_DIR/'extracted.txt').exists():
        subprocess.run(['tar.exe','-xf',ARCHIVE.name],check=True)
        (LEAN_DIR/'extracted.txt').write_text(digest)
    subprocess.run([str((LEAN_DIR/'bin/lean.exe').resolve()),'--version'],check=True)
    print('Lean compiler ready',flush=True)
def unpack_git(url,commit,root,name):
    marker=root/'.source-commit'
    if marker.exists() and marker.read_text().strip()==commit:return
    target=Path('sources')/(name+'.zip')
    if not target.exists():
        data=fetch('https://codeload.github.com/'+url.split('github.com/')[-1]+'/zip/'+commit)
        target.write_bytes(data)
    with target.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
    if PINS[name]!={'revision':commit,'archive_sha256':digest}:
        raise ValueError(('unexpected archive',name,commit,digest))
    with zipfile.ZipFile(target) as z:
        if z.comment and z.comment.decode()!=commit:raise ValueError((name,z.comment))
        for f in z.infolist():
            if f.is_dir():continue
            rel=Path(*Path(f.filename).parts[1:])
            dest=root/rel
            if not dest.resolve().is_relative_to(root.resolve()):raise ValueError(f.filename)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(z.read(f))
    marker.write_text(commit+'\n')
    print('source',name,commit,flush=True)
def sources():
    Path('sources').mkdir(exist_ok=True)
    root=Path('ml')
    unpack_git('https://github.com/leanprover-community/mathlib4',ML_REV,root,'mathlib')
    assert (root/'lean-toolchain').read_text().strip()==f'leanprover/lean4:v{VERSION}'
    packages=json.loads((root/'lake-manifest.json').read_text())['packages']
    def get(p):
        assert p['url'].startswith('https://github.com/')
        unpack_git(p['url'],p['rev'],root/'.lake/packages'/p['name'],p['name'])
    with Pool(6) as pool:list(pool.map(get,packages))
    print('All sources available',flush=True)
if __name__=='__main__':
    with Pool(2) as pool:
        compiler=pool.submit(lean)
        libs=pool.submit(sources)
        libs.result()
        compiler.result()

