from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));prev=base/'dirk14-interposed-measured-zero-nine-adjoints-real-order-thirteen';assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='1347fe7415cbe43c5e92bbb920ca542a7bf8778d7b7b2f367b21bc70b6bb6584'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 sha,f=line.split();assert hashlib.sha256((prev/f).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(prev))
