"""Standalone exact and directed real check; python-flint 0.9.0."""
from flint import fmpq_mpoly_ctx, fmpq_poly as P, fmpq as F, acb, ctx

assert __debug__
PC=fmpq_mpoly_ctx.get(("r","y","X"))
r0,y0,X=PC.gens()
Y=1-X
x=P([0,1])
L75=x-F(3,4)
Hpos=x*x-F(8,3)*x+2

def primitive(p, j=0):
    return PC.from_dict({(a,b,k+j+1):v/(k+j+1)
                         for (a,b,k),v in p.to_dict().items()})
def integral(p,j=0):
    d={}
    for (a,b,k),v in p.to_dict().items():
        d[a,b,0]=d.get((a,b,0),0)+v/(k+j+1)
    return PC.from_dict(d)

def build(r,y,Q,R):
    H=X*(X-r)
    W=Q*Y*(Y-y)*R
    J=integral(W)-primitive(W)
    w=[integral(W*H,j) for j in range(4)]
    m=[integral(J*H,j) for j in range(3)]
    n=[integral(J*primitive(H,j)) for j in range(2)]
    q=[integral(J*Q*X,j) for j in range(2)]
    B=integral(J*primitive(Q*X))
    D=w[0]*w[2]-w[1]**2
    S=w[0]*w[3]-w[1]*w[2]
    T=w[1]*w[3]-w[2]**2
    G0=m[0]*m[2]-m[1]**2
    G1=D*m[1]**2-S*m[0]*m[1]+T*m[0]**2
    G2=m[0]*n[1]-m[1]*n[0]
    G3=D*m[0]*(w[1]*B-m[0]*(B+q[1]))-(S*m[0]-D*m[1])*(w[0]*B-m[0]*q[0])
    return D,m,B,(G0,G1,G2,G3)

def to_one(p,j):
    d=p.to_dict()
    assert all(all(v==0 for i,v in enumerate(k) if i!=j) for k in d)
    return P([d.get(tuple(i if a==j else 0 for a in range(3)),0)
              for i in range(p.degrees()[j]+1)])
def spec(p,j,a):
    d={}
    for k,v in p.to_dict().items():
        w=list(k);w[j]=0;w=tuple(w)
        d[w]=d.get(w,0)+v*a**k[j]
    return PC.from_dict(d)
def coefficient(p,j,d):
    return PC.from_dict({tuple(0 if i==j else u for i,u in enumerate(k)):v
                         for k,v in p.to_dict().items() if k[j]==d})
def gcd(polys):
    a,*tail=polys
    for b in tail:
        a=a.gcd(b)
    return a
def projection(polys,j):
    return [to_one(polys[0].resultant(b,1-j),j) for b in polys[1:]]
def remove_live(p,bad):
    out=PC.constant(1)
    for f,k in p.factor()[1]:
        if f.gcd(bad).is_constant():
            out*=f
    return out

r=y=F(3,4)
_,m,B,G=build(r,y,2*(r0-2)*Y**2+3*y*Y-r0*y*y,X-1+r0*y)
for pols in (G,(*m,B)):
    assert gcd([to_one(p,0) for p in pols])==1
print("Exceptional earliest r=y=3/4: both exact univariate t gcds are 1.")

r,y=r0,y0
A=6*r*r-16*r+12
E=A-6*y*y
N=2*A+6*y*(2*r-3)
Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
D,m,B,G=build(r,y,Q,E*(X-1)+N*y)
assert [p.degrees() for p in G]==[(10,10,0),(20,20,0),(10,10,0),(26,27,0)]
for pols,k in ((G,4),((*m,B),2)):
    assert gcd([to_one(spec(p,0,F(3,4)),1) for p in pols])==L75**k
print("On live earliest denominator, r=3/4 forces y=3/4 in either charge branch.")
regular=[remove_live(p,E*y*D*m[0]) for p in G]
singular=[remove_live(p,E*y) for p in (*m,B)]
for pa,pb in ((G,regular),((*m,B),singular)):
    assert [p.degrees() for p in pa]==[p.degrees() for p in pb]
axes=[]
for j in (0,1):
    sing=projection(singular,j)
    assert [p.degree() for p in sing]==[38,38,47]
    sg=L75**4*(Hpos**2 if j==0 else x**4)
    assert gcd(sing)==sg
    reg=projection(regular,j)
    assert [p.degree() for p in reg]==[304,152,398]
    rg=L75**16*(Hpos**8 if j==0 else x**16)
    a,b=divmod(gcd(reg),rg)
    assert not b and a.degree()==30 and gcd((a,a.derivative()))==1
    axes.append(a)
Rr,Ry=axes
print("Regular axes: degree-30 factors, plus (r-3/4)^16, (r²-8r/3+2)^8 or (y-3/4)^16, y^16.")
print("Zero-charge axes: only the displayed boundary factors; the r quadratic is strictly positive.")
M0=to_one(m[0].resultant(m[1],1),0)
M1=to_one(m[0].resultant(m[1],0),1)
assert not M0%Rr
assert M1/M1[M1.degree()]==Ry*L75**4*x**4
assert Rr.gcd(to_one(coefficient(m[0],1,5),0))==1
assert Ry(F(3,4))!=0 and Ry(0)!=0
print("Exact zero-pivot matching: regular r factor divides Res_y(m0,m1), keeping lc_y(m0) live.")

def roots(p):
    z=p.complex_roots()
    assert len(z)==p.degree() and all(k==1 for _,k in z)
    a=[v for v,k in z]
    assert all(v.imag.is_zero() or not v.imag.contains(0) for v in a)
    assert all(not a[i].overlaps(a[j]) for i in range(len(a)) for j in range(i))
    return a
def pre(p):
    d=p.to_dict()
    assert all(k==0 for a,b,k in d)
    return [[(b,v) for (a,b,k),v in d.items() if a==i]
            for i in range(p.degrees()[0]+1)]
def ev(p,x,y):
    z=acb(0)
    powers=[y**j for j in range(max(j for row in p for j,v in row)+1)]
    for row in reversed(p):
        z=z*x+sum(v*powers[j] for j,v in row)
    return z
ctx.prec=512
rs=sorted((a for a in roots(Rr) if a.imag.is_zero()), key=lambda a:a.real.mid())
ys=sorted(roots(Ry)+[acb(0),acb(F(3,4))],
          key=lambda a:(float(a.real.mid()),float(a.imag.mid())))
assert len(rs)==4 and len(ys)==32 and sum(a.imag.is_zero() for a in ys)==6
assert all(not ys[i].overlaps(ys[j]) for i in range(len(ys)) for j in range(i))
gp=list(map(pre,G))
mp=list(map(pre,m[:2]))
reg_other=sing_other=0
for i,r in enumerate(rs):
    gs=[];ms=[]
    for j,y in enumerate(ys):
        if all(ev(p,r,y).contains(0) for p in mp):
            ms.append(j)
        else:
            sing_other+=1
        if not y.imag.is_zero() or y==0:
            continue
        if all(ev(p,r,y).contains(0) for p in gp):
            gs.append(j)
        else:
            reg_other+=1
    assert len(ms)==1 and gs==ms
    j,=ms
    assert ys[j].imag.is_zero() and ys[j]!=0 and ys[j]!=acb(F(3,4))
    print(f"{i}: exact real false-regular match in y box {j}, r={r.real.str(14)}, y={ys[j].real.str(14)}.")
assert reg_other==16 and sing_other==124
print("All four real regular survivors have m0=m1=0 exactly, contradicting regularity.")
