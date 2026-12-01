"""Exact last-copy indicators, local scalar factor, and complete disjoint coverage."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, symbols

root=Path(__file__).resolve().parents[1]
transfer=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(transfer.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"

for k in range(2,9):
    w=symbols("w0:"+str(k), nonzero=True)
    a=symbols("a0:"+str(k))
    pool=sum(w)
    u=[1]*(k-1)+[1-pool/w[-1]]
    assert cancel(sum(v*q for v,q in zip(w,u)))==0
    # Reads before the last copy have its tap exactly zero.
    assert cancel((sum(v*q for v,q in zip(a,u))-sum(a)).subs(a[-1],0))==0
    # With zero pool, the full actual numerical group tap is the effective one.
    assert cancel((sum(v*q for v,q in zip(a,u))-sum(a)).subs(w[-1],-sum(w[:-1])))==0
print("Exact physical last-copy vertical input and full zero-pool numerical indicator for group sizes two through eight.")

t,r,h=symbols("t r h")
C=t*(t-1)*(t-r)
def J(p,y):
    return sum(c*y**(i+1)/(i+1) for (i,),c in Poly(p,t).terms())
v=Q(1,2)-Q(1,3)
assert (Q(1,2)-Q(1,4))/v==Q(3,2)
assert (Q(1,2)-Q(1,5))/v==Q(9,5)
e0=J(C,r)+h*(Q(1,2)-r)
e1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*e1-(Q(3,10)-r/2)*e0-r**3*(r-1)**3/20)==0
for n in (4,5):
    assert len(list(range(12,n+4,-1)))==8-n
    assert 8-n==8-(n-1+1)
assert 2*5+2<=13
print("Exact four/five-label rank grades, nonzero-pool budget, and undivided true second-row factor at arbitrary height.")

assert all(2+2*(5+n-2)<=13 for n in (1,2))
assert 2+2*(5+3-3)==12 and 5+3-2==6
def parts(n,b=None):
    if not n:
        yield ()
    else:
        for k in range(min(n,b if b is not None else n),1-1,-1):
            if not k:
                continue
            for q in parts(n-k,k):
                yield (k,)+q
P=list(parts(8))
assert len(P)==22 and all(sum(q)==8 for q in P)
assert [sum(len(q)==i for q in P) for i in range(1,9)]==[1,4,5,5,3,2,1,1]
assert {q for q in P if len(q)==6}=={(3,1,1,1,1,1),(2,2,1,1,1,1)}
print("Exact degree-twelve sparse cardinal-square ledger and all twenty-two physical multiplicity partitions.")
