"""Negative controls for the release checkers, run only on isolated disposable copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import redirect_stdout
from io import StringIO
import re, subprocess, sys, shutil

HERE=Path(__file__).resolve().parent
src=HERE.parent
sys.path.insert(0,str(src/'checks'))
sys.path.insert(0,str(src/'formal'))
sys.path.insert(0,str(src/'prime'))
import certificates, transcripts, verify

def must_fail(desc, callable_, message):
    try:
        with redirect_stdout(StringIO()):
            callable_()
    except (ValueError, RuntimeError, ArithmeticError) as exc:
        if message not in str(exc):raise
        print("REJECTED",desc)
    else:
        raise RuntimeError("False acceptance: "+desc)

def test():
    with TemporaryDirectory(dir=HERE) as tmp:
        tmp=Path(tmp)
        d=tmp/'extracted'
        d.mkdir()
        for item in (src/'SHA256SUMS').read_text('utf8').splitlines():
            _,filename=item.split('  ',1)
            original=(src/filename).resolve()
            dest=(d/filename).resolve()
            if not original.is_relative_to(src) or not dest.is_relative_to(d):
                raise ValueError("Unexpected path")
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(original,dest)
        shutil.copyfile(src/'SHA256SUMS',d/'SHA256SUMS')
        subprocess.run([sys.executable,'-B',str(d/'integrity.py')],check=True)
        certificates.FORMAL=d/'formal'
        certificates.HERE=d/'checks'
        p=d/'formal'/'Bridge'/'Data.lean'
        orig=p.read_text('utf8')
        p.write_text(orig.replace('#[10, 9, 7, 1]','#[9, 9, 7, 1]',1),encoding='utf8')
        must_fail('wrong row inverse',certificates.small_rows,'geometry check failed')
        proc=subprocess.run([sys.executable,'-B',str(d/'integrity.py')],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if proc.returncode==0 or b'SHA-256 mismatch' not in proc.stderr:raise RuntimeError('integrity')
        print('REJECTED file digest mismatch')
        p.write_text(orig.replace('73926, 73844, 73768','73926, 73927, 73768',1),encoding='utf8')
        must_fail('nonmonotone cap table',certificates.small_rows,'geometry check failed')
        p=d/'formal'/'Geo'/'Trees.lean'
        orig=p.read_text('utf8')
        p.write_text(re.sub(r'false, 0 => ⟨[^⟩]*⟩','false, 0 => ⟨L,L⟩',orig,count=1),encoding='utf8')
        must_fail('two unsplit triangles replacing 45 leaves',certificates.geometry,'geometry check failed')
        p=d/'formal'/'Params'/'Middle.txt'
        orig=p.read_bytes()
        p.write_bytes(b'0\n'+orig.split(b'\n',1)[1])
        must_fail('ineligible interval code',certificates.parameters,'geometry check failed')
        p=d/'checks'/'pairs.csv'
        arr=p.read_text('ascii').splitlines()
        arr[1]=arr[2]
        p.write_text('\n'.join(arr)+'\n',encoding='ascii')
        proc=subprocess.run([sys.executable,'-B',str(d/'checks'/'test_construct.py')],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if proc.returncode==0 or b'ArithmeticError: pairs' not in proc.stderr:raise RuntimeError('pair check')
        print('REJECTED duplicated representation in the explicit example')
        raw=(d/'evidence'/'applications.log').read_text('utf8')
        raw=raw[raw.index("+ lean -j2 -s 65536 ApplicationsAudit.lean"):]
        expected=verify.audit_requirements()["ApplicationsAudit"]
        verify.verify_audit(raw,expected)
        for term in ['sorryAx','unknown_axiom','Lean.ofReduceBool']:
            changed=raw.replace('Ruzsa.Geo.domainA._native.native_decide.ax_1_1',term,1)
            must_fail('substituted dependency '+term, lambda: verify.verify_audit(changed,expected),
                      'diagnostics' if term=='sorryAx' else 'Unexpected axiom report')
        for name in ('core.log','full.log'):
            record=d/'evidence'/name
            if not record.is_file(): continue
            complete=record.read_text('utf-8-sig')
            transcripts.check(name, complete)
            partial=complete.split('PASS Lean 4.35.0, scope ')[0]
            must_fail('truncated '+name,lambda: transcripts.check(name,partial),'transcript')
            must_fail('traceback following '+name,
                      lambda: transcripts.check(name, complete+'\nTraceback (most recent call last):\n'),
                      'transcript')
        cross = (d/'evidence'/'second-logic.log').read_text('utf8')
        transcripts.check('second-logic.log',cross)
        changed_digest = re.sub(r'SHA-256 [0-9a-f]{64}', 'SHA-256 '+'0'*64, cross)
        must_fail('different export in second checker',
                  lambda: transcripts.check('second-logic.log', changed_digest), 'transcript')
        incomplete = re.sub(r'checked \d+ declarations','checked 1 declarations', cross)
        must_fail('too few declarations in second checker',
                  lambda: transcripts.check('second-logic.log', incomplete), 'transcript')
        # Exercise the same search-root check as the documented Windows build.
        ml=tmp/'ml'
        lib=ml/'.lake'/'build'/'lib'/'lean'
        obj=lib/'Mathlib'/'Data'/'ZMod'/'Basic.olean'
        obj.parent.mkdir(parents=True)
        obj.touch()
        (ml/'Mathlib.lean').touch()
        (ml/'.source-commit').write_text('0'*40,encoding='ascii')
        must_fail('unexpected Mathlib revision',lambda: verify.check_mathlib([str(lib)]),'Expected Mathlib')
        if (d/'prime'/'prepare.py').is_file():
            import prepare
            prepare.BASE=d/'prime'/'Upstream'
            with (prepare.BASE/'source.zip').open('r+b') as archive:
                archive.seek(37)
                x=archive.read(1)[0]
                archive.seek(37)
                archive.write(bytes([x^1]))
            must_fail('corrupted upstream archive',prepare.unpack,'Mismatched upstream source archive')
            print('PASS 17 negative controls')
        else:
            print('PASS 14 negative controls')

if __name__=='__main__':
    test()
