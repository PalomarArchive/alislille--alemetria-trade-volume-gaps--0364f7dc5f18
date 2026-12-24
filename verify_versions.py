"""Проверить все ревизии, указанные в исходном lake-manifest.json."""
from pathlib import Path
import json,subprocess
m=json.loads(Path('lake-manifest.json').read_text())
for lib in m['packages']:
 p=Path(m['packagesDir'])/lib['name']
 assert lib['type']=='git'
 h=subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
 print(lib['name'],h,lib['rev']==h,sep='\t')
 assert h==lib['rev']
 subprocess.run(['git','-C',str(p),'diff','--quiet','HEAD','--'],check=True)
print('all pinned revisions verified')
