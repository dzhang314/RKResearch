from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import hashlib,sys
prev=Path(__file__).resolve().parents[1]/'dirk14-delayed-quintic-genuine-grade-six-order-twelve'
assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='0948dff3295db8f2eb352f07e6ef85e15c2202b901d679bd6d1552a63785e573'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((prev/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(prev))
import qmatch
from qmatch import *
from predecessor import rt,tr,sz,fact
