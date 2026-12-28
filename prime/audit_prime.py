"""Check the exact dependency closure and the Lean axiom reports for the prime interval."""
import json
import re
import subprocess
import sys
from pathlib import Path

BASE=Path(__file__).resolve().parent
UP=BASE/'Upstream'
EXPECTED={'riemannHypothesis','SchoenfeldRH.schoenfeld_large_of_RH',
          'Ruzsa.Params.interval_from_schoenfeld','Ruzsa.Params.primeGap435'}
AXIOMS={'propext','Classical.choice','Quot.sound'}

def run(command):
    proc=subprocess.run(command,cwd=BASE,encoding='utf8',stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    print(proc.stdout,flush=True)
    proc.check_returncode()
    return proc.stdout

def audit():
    graph=json.loads((UP/'graph.json').read_text(encoding='utf8'))
    if len(graph)!=873 or not {'Main','SchoenfeldRH.LargeRH'}<=graph.keys():
        raise RuntimeError('Unexpected graph')
    # Count only artifacts with consistent receipts, transitively including all imports.
    out=run([sys.executable,'Upstream/build.py','--max','0'])
    if 'resume 873 pending 0 ' not in out or 'built 873 errors [] unresolved 0' not in out:
        raise RuntimeError('Upstream replay is incomplete')
    warnings=0
    for k in graph:
        log=(UP/'logs'/(k+'.txt')).read_text(encoding='utf8')
        if re.search(r'declaration uses .sorry.|error:|unknown axiom',log,re.I):
            raise RuntimeError('Review compiler diagnostics for '+k)
        warnings+=log.count('warning:')
    print('Upstream modules:',len(graph),'warnings:',warnings,flush=True)
    out=run(['lean','-j2','Ruzsa/PrimeAudit.lean'])
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out,re.S)
    if len(entries)!=len(EXPECTED) or {k for k,_ in entries}!=EXPECTED:
        raise RuntimeError('Missing or unexpected axiom output')
    for k,axioms in entries:
        if {a.strip() for a in axioms.split(',')}!=AXIOMS:
            raise RuntimeError('Unexpected axioms for '+k)
    print('PASS: 873 upstream receipts and four standard axiom reports')

if __name__=='__main__':audit()

