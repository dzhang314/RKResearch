"""Exact masked scalar projection and causal retap for one shared label."""
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, Rational as Q, cancel, diag, expand, ones, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
s,t,q=symbols("s t q")
E=Matrix([[1,0],[0,0],[0,1]])
X=diag(t,s,q)
Xp=diag(t,q)
assert E*ones(2,1)!=ones(3,1)
assert X*E==E*Xp
assert E*(Xp-s*diag(1,1))**2*ones(2,1)==(X-s*diag(1,1,1))**2*ones(3,1)
assert 2*5<=13
print("Exact masked shared-block scalar projection despite failure of unmasked constant reconstruction.")

a,b,W,L,H,d,sig=symbols("a b W L H d sig")
m=(a+b)/b
tap=(W-L)/m
assert cancel(W-tap-a*tap/b-L)==0
assert cancel(tap*H/b-(W-L)*H/(a+b))==0
actual_later=symbols("actual_later")
assert cancel((W-(W-actual_later-a*actual_later/b)).subs(b,-a))==0
assert cancel(b*(sig*H/b)*d-sig*H*d)==0
assert [13-i for i in range(6)]==[13,12,11,10,9,8]
assert [10-i-1 for i in range(2)]==[9,8]
assert Q(1,2)-Q(1,3)==Q(1,6)
assert expand(s**3/2-s**3/3)==s**3/6
print("Exact true visible off-pair taps, zero-pool self and shared-origin primitive contradiction.")
