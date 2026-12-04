from pathlib import Path
import sys,hashlib,os
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
prior=base/'dirk14-tilted-fourteen-marks-seven-complete-order-thirteen'
assert hashlib.sha256((prior/'SHA256SUMS').read_bytes()).hexdigest()=='720fc752b0c4dbc8f44ccd7b6cc34dc4c0d4a3eff022f749429cb8ad60de9fd1'
for line in (prior/'SHA256SUMS').read_text().splitlines():
 h,n=line.split();assert hashlib.sha256((prior/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prior))
from tiltgeometry import *
