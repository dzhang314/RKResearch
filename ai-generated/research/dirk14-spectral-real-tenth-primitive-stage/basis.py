from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
def pinned(name,sha):
 p=base/name
 assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()==sha
 for entry in (p/'SHA256SUMS').read_text().splitlines():
  h,n=entry.split();assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
 sys.path.insert(0,str(p));return p
sc=pinned('dirk14-five-site-spectral-inlet-real-order-twelve','e43bfde0a9aee7e4d1456990feca339921ff5f0dd1caeebd305214206972f1c4')
oldj=pinned('dirk14-sixteen-mark-two-gate-real-size-eight-rank-sixteen','d981bfa9683141f0b036b3b573f620c8c56b076daed539fa63b42eb42bf575ea')
import jets as ad
from arithmetic import *
from geometry import oldmark,h2,N,K3,Ps,Qs,B,JP,EE,WW
