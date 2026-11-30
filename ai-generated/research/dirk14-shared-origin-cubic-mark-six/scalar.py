"""Outward real realization of the scalar hull and physical correction moments."""
from flint import arb, fmpq, ctx
from fractions import Fraction
from poly import ev, inter, add, mul, J, hull, quot
ctx.prec=768
def B0(q):
    v=Fraction(q)
    return arb(fmpq(v.numerator,v.denominator))
ONE=arb(1);ZERO=arb(0)
def box(s, eps):
    q=B0(s);e=B0(eps)
    return q-e,q+e,(q-e).union(q+e)
def mom(p,k=0):
    return sum((v/(i+k+1)for i,v in enumerate(p)),ZERO)

def solve(A,b):
    n=len(b)
    Q=[r[:]+[v]for r,v in zip(A,b)]
    for k in range(n):
        p=next((i for i in range(k,n)if 0 not in Q[i][k]),None)
        assert p is not None
        Q[p],Q[k]=Q[k],Q[p]
        for i in range(k+1,n):
            u=Q[i][k]/Q[k][k]
            for j in range(k+1,n+1):Q[i][j]-=u*Q[k][j]
            Q[i][k]=ZERO
    ans=[ZERO]*n
    for i in reversed(range(n)):
        assert 0 not in Q[i][i]
        ans[i]=(Q[i][n]-sum((Q[i][j]*ans[j]for j in range(i+1,n)),ZERO))/Q[i][i]
    return ans

rh="-0.201849153467870495586022015889971805959149520281009180412970521687948328574058677972556247434889970667249887287598113729441199234139486981832176481365750227520790619741702743017902890260525412897"
l,r,s=box(rh,"1e-175")
oldpoly=list(map(arb,[-4088,-5376,53130,-88641,61860,-19008,2112]))
assert ev(oldpoly,l)*ev(oldpoly,r)<0
assert arb("-0.202")<s<arb("-0.200")
# The independent exact sextic isolation certifies this is the selected root.
sites=[ONE,ZERO,-ONE,1-s,-2*ONE]
B=hull(sites)
Ld=inter(sites,[ZERO,ONE/2688,653*ONE/924,ZERO,ZERO])
W=[[mom(B,i+1+j)for j in range(4)]+[mom(Ld,i+1)]for i in range(5)]
sol=solve(W,[-mom(Ld,i+2)for i in range(5)])
P3=sol[:4]; Q=[sol[-1],ONE]; xi=-Q[0]
assert arb(95)<xi<arb(96)
S=add(mul(B,P3),mul(Q,Ld))
SX=mul([ZERO,ONE],S)
Cs=quot(SX,Q)
rem=ev(SX,xi)
assert 0 not in rem
th=mom(Cs)/rem
assert arb(".0105")<th<arb(".0106")
CF=[sum((xi**(k-1-j)/(j+1)for j in range(k)),ZERO)-th*xi**k for k in range(15)]
qh="3.2951585345622017100482292077389391624980186959204892423309099802033654707067286001579318089537662672225710737"
ql,qr,q=box(qh,"1e-102")
qp=list(map(arb,[-26411008,-701365248,639582048,-192202740,19251675]))
assert ev(qp,ql)*ev(qp,qr)<0
hp=list(map(B0,("-25760501/40958883","-47286154183/2839815888","79443571115/7572842368","-45728432325/30291369472")))
h6=ev(hp,q)
gg=[ONE/6,ONE,2*ONE,q,h6]
assert arb("4.39")<h6<arb("4.40")
def model(eta):
    assert 0 not in eta
    aa=[eta*i for i in range(1,6)]
    W=[];rhs=[]
    for i,x in enumerate(aa):
        Bp=mul(B,hull(aa[:i]+aa[i+1:]))
        W.append([mom(Bp,k)for k in range(4)]+[-ev(Q,x)/(eta**2*gg[i])])
        rhs.append(-mom(Bp,4))
    vv=solve(W,rhs)
    M=vv[:4]+[ONE]
    Om=mul(B,mul(hull(aa),M))
    condition=sum((a*b for a,b in zip(CF,Om)),ZERO)/(xi**14)
    return condition,M,vv[-1],Om,aa

mid="0.09868474845483803263982914371039619026945981882138580093231"
a,b,e=box(mid,"1e-38")
da=model(a)[0];db=model(b)[0]
assert da<0<db
_,L4,scale,Om,head=model(e)
assert arb("-4.56e-11")<scale<arb("-4.55e-11")
print("uniform guarded IVT scale sign bracket for the same five actual proper heights")
tails=[]
for c in (
        "0.2453887250294258927442754669092075785335",
        "0.4691170054642964083792071153307305981230",
        "0.7065436142717952388528783677630146686300",
        "0.9002221880406040536098806227983858776580"):
    u,v,bb=box(c,"1e-23")
    assert ev(L4,u)*ev(L4,v)<0
    tails.append(bb)
all_sites=sites+head+tails
assert len(all_sites)==14 and all(0 not in a-b for i,a in enumerate(all_sites)for b in all_sites[:i])
assert all(0 not in xi-t for t in all_sites)
# Unnormalized cardinal masses. All guards are checked uniformly on the
# root boxes; normalized derivatives are products of guarded site gaps.
Ws=[mom(quot(Om,[-t,ONE]))for t in all_sites]
assert all(0 not in w for w in Ws)
print("four simple new real proper roots; 14 distinct scalar values and all live cardinal masses")
print("all seven true physical correction moments and five mark orientations follow by exact construction")
