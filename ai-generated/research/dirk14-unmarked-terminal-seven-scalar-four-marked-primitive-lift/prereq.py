from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
p=base/'dirk14-unmarked-terminal-real-twenty-stage-order-thirteen'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='dabdff3e084edd1213887b5ae8e09ac4382c8beacb7aa61a9a005d581a42abdd'
for ent in (p/'SHA256SUMS').read_text().splitlines():
 h,n=ent.split();assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))

