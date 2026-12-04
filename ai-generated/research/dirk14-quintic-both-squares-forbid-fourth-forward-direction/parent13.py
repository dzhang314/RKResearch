from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-isotropic-delayed-quintic-real-order-thirteen'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='fb1cbc93b24d77c29221ef4d276e3a042f0b51874b9aa242197b38a76ac47924'
for line in (p/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(p))
from full import *
