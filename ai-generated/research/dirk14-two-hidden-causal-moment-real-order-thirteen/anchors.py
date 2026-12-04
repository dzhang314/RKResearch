from pathlib import Path
import hashlib,sys
here=Path(__file__).resolve().parent
prev=here.parents[0]/'dirk14-two-hidden-simple-pole-real-order-twelve'
anc=here.parents[0]/'dirk14-isotropic-delayed-quintic-real-order-thirteen'
for p,digest0 in [(prev,'c0501b7cb5991831e2b7f1bc2a7288bf972a47c7734fef831e247f51310c90e6'),(anc,'fb1cbc93b24d77c29221ef4d276e3a042f0b51874b9aa242197b38a76ac47924')]:
 assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()==digest0
 for line in (p/'SHA256SUMS').read_text().splitlines():
  dg,f=line.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(prev))
from twoliteral import *
from tworeal import A,P,M,nz,rt,check,O,Z
from twotable import original
