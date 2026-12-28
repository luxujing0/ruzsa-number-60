"""Select the transitive source closure for the prime interval proof."""
import hashlib
from pathlib import Path, PurePosixPath
import argparse, re, json, tarfile, urllib.request
BASE=Path(__file__).resolve().parent
REPOS={'grh':'lsernau/grh-lean','sch':'AndrewVSutherland/schoenfeld-rh-lean'}
PINS=[
    ('grh','72fead102f663d5c7a407964a13dc0cf9d977207','55b10ac94709eb3e00a3841b6c4e46c0ba6eefca9bda1f8f815f3b9630cfc3cd','grh-compact/','src/'),
    ('sch','0e52d7b1a83fb548f6395546828a923a2e3d9627','42e591c5ac997b86621f563061cd1e0a7ba1d4ef6daf3b89bcf11fee2a06a430','','')
]
def unpack(archives):
    paths={}
    for prefix,rev,digest,root,sub in PINS:
        src=archives/f'{prefix}-{rev}.tar.gz'
        if not src.is_file():
            archives.mkdir(parents=True,exist_ok=True)
            url=f'https://codeload.github.com/{REPOS[prefix]}/tar.gz/{rev}'
            with urllib.request.urlopen(url,timeout=180) as r:
                data=r.read()
            if hashlib.sha256(data).hexdigest()!=digest:raise RuntimeError('bad download '+prefix)
            src.write_bytes(data)
        if hashlib.sha256(src.read_bytes()).hexdigest()!=digest:raise RuntimeError('bad source '+prefix)
        out=BASE/prefix
        out.mkdir(parents=True,exist_ok=True)
        with tarfile.open(src,'r:gz') as ar:
            for f in ar:
                if not f.isfile():continue
                name=f.name.split('/',1)[1]
                if not name.startswith(root):continue
                name=name[len(root):]
                if name.endswith('.lean'):
                    if not name.startswith(sub):continue
                    name=name[len(sub):]
                    if name in ('Challenge.lean','Solution.lean'):continue
                    k=name[:-5].replace('/','.')
                    assert k not in paths
                    paths[k]=prefix
                elif Path(name).name not in ('LICENSE','NOTICE','README.md','UPSTREAM.md','ATTRIBUTION.md','REFERENCES.md','lakefile.toml','lean-toolchain'):continue
                if '..' in PurePosixPath(name).parts or not (out/name).resolve().is_relative_to(out):
                    raise ValueError('unsafe archive path '+name)
                (out/name).parent.mkdir(parents=True,exist_ok=True)
                data=ar.extractfile(f).read()
                if (out/name).is_file():
                    if (out/name).read_bytes()!=data:raise RuntimeError('different source '+name)
                else:(out/name).write_bytes(data)
    return paths
def deps(t):
    # All imports live in the header. Ignore Lean comments and documentation.
    s=re.sub(r'/-.*?-/','',t,flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    return re.findall(r'(?m)^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.\u0080-\uffff\']+)',s)
def scan(paths):
    graph={}; extern=set(); notes=[]
    def visit(k):
        if k in graph:return
        if k not in paths:
            extern.add(k);return
        home=paths[k]
        p=BASE/home/(k.replace('.','/')+'.lean')
        body=p.read_text(encoding='utf-8-sig')
        ds=deps(body)
        graph[k]=dict(home=home,imports=ds,sha=hashlib.sha256(p.read_bytes()).hexdigest())
        for i,line in enumerate(body.splitlines(),1):
            if re.search(r'\b(sorry|admit|axiom|unsafe|extern|implemented_by|native_decide|run_cmd|elab_rules|initialize|IO\.|System\.|import_all|Lean\.ofReduceBool)\b|#eval',line):
                notes.append((k,i,line.strip()[:150]))
        for d in ds:visit(d)
    for name in ('Main','SchoenfeldRH.LargeRH'):visit(name)
    print('selected',len(graph),'available',len(paths),'external',len(extern),'other',sorted(k for k in extern if not k.startswith('Mathlib')))
    print('notes to review',len(notes))
    (BASE/'review.txt').write_text('\n'.join(str(x) for x in notes),encoding='utf8')
    (BASE/'imports.txt').write_text('\n'.join(sorted(extern))+'\n',encoding='utf8')
    (BASE/'graph.json').write_text(json.dumps(graph,sort_keys=True,indent=1),encoding='utf8')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--archives',type=Path,default=BASE/'archives')
    scan(unpack(ap.parse_args().archives))

