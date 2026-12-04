from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import hashlib,sys
prev=Path(__file__).resolve().parents[1]/'dirk14-quintic-double-pole-zero-model-basis'
assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='6cb2707269a9a075f27d7838289356cc7851419386039fa70add0c3d332f4b89'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((prev/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(prev))
from certificate import adj,rt,tr,sz,fact
