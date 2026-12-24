"""Generate a Lean audit command from named targets, then check it with Lake."""
import argparse, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--modules',nargs='+',required=True)
p.add_argument('--roots',nargs='+',required=True)
a=p.parse_args()
sources = ''.join('import '+m+'\n' for m in a.modules)+'import AuditTerms\nopen GapsVerification\n'
for r in a.roots:sources += '#check '+r+'\n#print axioms '+r+'\n'
sources += 'set_option maxHeartbeats 0 in\nrun_cmd Lean.Elab.Command.liftCoreM <| GapsAudit.audit ['+', '.join(chr(96)+'GapsVerification.'+r for r in a.roots)+']\n'
subprocess.run(['lake','env','lean','-o','.lake/build/lib/lean/AuditTerms.olean','AuditTerms.lean'],check=True)
subprocess.run(['lake','env','lean','--stdin'],input=sources,text=True,check=True)
