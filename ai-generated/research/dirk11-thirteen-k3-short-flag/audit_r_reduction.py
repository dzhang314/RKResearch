"""Check a recovered trace numerator for r at independent degree-one places."""
from pathlib import Path
import json
import sys
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

here=Path(__file__).resolve().parent
old=here.parent/"dirk11-thirteen-k3-unramified-9049"
f=list(map(int,json.loads((old/"d360.json").read_text())))
a,pp=[list(map(int,v)) for v in json.loads((old/"clock-numerators.json").read_text()).values()]
r=list(map(int,json.loads(Path(sys.argv[1]).read_text())))
t=49898940326153745887083539334598098849623833636168814344480370
j4=[1,-14,56,-84,42];j5=[-1,20,-120,300,-330,132]
def mod_eval(cs,z,p):
    res=0
    for w in reversed(cs):res=(res*z+w)%p
    return res

for p,z,a0,p0,r0 in [(109,43,96,61,54),(131,127,60,114,99),(331,209,53,289,322)]:
    assert not mod_eval(f,z,p)
    df=mod_eval([i*c for i,c in enumerate(f)][1:],z,p)
    J4,J5=(mod_eval(g,z,p) for g in (j4,j5))
    h=[pow(z,i,p)*(j5[i]*J4-(j4[i] if i<5 else 0)*J5)%p for i in range(6)]
    for i in range(5,0,-1):h[i-1]=(h[i-1]+h[i])%p
    assert h[0]==0
    Q=h[1:];l=Q[-1]
    ca=pow(t,9,p)*l%p;cp=2*pow(t,36,p)*pow(l,4,p)%p
    assert mod_eval(a,z,p)*pow(ca*df%p,-1,p)%p==a0
    assert mod_eval(pp,z,p)*pow(cp*df%p,-1,p)%p==p0
    for i in range(4,0,-1):Q[i-1]=(Q[i-1]+a0*Q[i])%p
    assert Q[0]==0
    s0,s1,s2,l=Q[1:]
    h=p0*p0*(s2-l*p0)-(p0+6)*s0
    ell=3*h-l*p0**3
    H=12*h
    F3=(((8*p0+6)*ell-p0*H)*(ell+H)-10*(2*p0+3)*ell*ell)%p
    weight=pow(t,18,p)*pow(ca,6,p)*pow(cp,7,p)*F3%p
    assert mod_eval(r,z,p)*pow(weight*df%p,-1,p)%p==r0
    print(f"Independent numerator reduction at ({p}, z={z}): a={a0}, p0={p0}, r={r0}")
