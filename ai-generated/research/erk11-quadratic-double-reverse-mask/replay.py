"""Exact projections and directed real/complex boxes; Python FLINT 0.9.0."""
import sys
from itertools import product
from flint import fmpq_mpoly_ctx, fmpq_poly, fmpq, acb, ctx

assert __debug__
sys.set_int_max_str_digits(0)
PC = fmpq_mpoly_ctx.get(("r", "y", "X"))
r0, y0, X = PC.gens()
Y = 1-X
L75 = fmpq_poly([-3, 4])/4

def primitive(p, shift=0):
    return PC.from_dict({(i,j,k+shift+1): c/(k+shift+1)
                         for (i,j,k),c in p.to_dict().items()})

def integral(p, shift=0):
    out = {}
    for (i,j,k),c in p.to_dict().items():
        out[i,j,0] = out.get((i,j,0),0)+c/(k+shift+1)
    return PC.from_dict(out)

def model(r, y, Q):
    W = Q*Y*(Y-y)
    H = X*(X-r)
    J = integral(W)-primitive(W)
    m = [integral(J*H,j) for j in range(4)]
    n = [integral(J*primitive(H,j)) for j in range(3)]
    w = [integral(W*H,j) for j in range(5)]
    D = m[0]*m[2]-m[1]**2
    S = m[0]*m[3]-m[1]*m[2]
    T = m[1]*m[3]-m[2]**2
    L = D*n[2]-S*n[1]+T*n[0]
    C0,C1,C2 = [D*w[j+2]-S*w[j+1]+T*w[j] for j in range(3)]
    R0 = C0*C2-C1**2
    A0 = D*(C1*m[1]-C0*n[1])-S*C0*m[1]+T*C0*m[0]
    A1 = D*(-C1*m[0]+C0*m[1]+C0*n[0])
    R1 = D*A0**2+S*A0*A1+T*A1**2
    assert m[0]*T == m[1]*S-m[2]*D
    return m,n,w,D,S,T,L,R0,R1

def coord(p, j, k):
    out = {}
    for e,c in p.to_dict().items():
        if e[j] == k:
            t=list(e); t[j]=0
            out[tuple(t)]=c
    return PC.from_dict(out)

def spec(p, j, value):
    out = {}
    for e,c in p.to_dict().items():
        t=list(e);t[j]=0;t=tuple(t)
        out[t]=out.get(t,0)+c*value**e[j]
    return PC.from_dict(out)

def univ(p, j):
    out=p.to_dict()
    assert all(all(val==0 for i,val in enumerate(e) if i!=j) for e in out)
    return fmpq_poly([out.get(tuple(i if a==j else 0 for a in range(3)),0)
                     for i in range(p.degrees()[j]+1)])

def gcd3(ps):
    return ps[0].gcd(ps[1]).gcd(ps[2])

# Actual singular earliest pivot: the formal first coordinate is t.
r = y = fmpq(3,4)
Q = 2*(r0-2)*Y**2+3*y*Y-r0*y*y
_,_,_,D,S,T,L,R0,R1 = model(r,y,Q)
assert gcd3([univ(p,0) for p in (L,R0,R1)]) == fmpq_poly([1])
assert gcd3([univ(p,0) for p in (D,S,T)]) == fmpq_poly([1])
print("Exceptional earliest pivot r=y=3/4: exact gcd 1 in t, for both reverse ranks.")

r,y = r0,y0
A = 6*r*r-16*r+12
E = A-6*y*y
N = 2*A+6*y*(2*r-3)
Q = 12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
m,n,w,D,S,T,L,R0,R1 = model(r,y,Q)
assert R1 % D**2 == 0
R1 = R1 // D**2
assert [p.degrees() for p in (D,S,T,L,R0,R1)] == [
    (6,6,0),(6,6,0),(6,6,0),(9,9,0),(18,18,0),(30,30,0)]

for pols,k in [((L,R0,R1),3), ((D,S,T),2)]:
    assert gcd3([univ(spec(p,0,fmpq(3,4)),1) for p in pols]) == L75**k
print("Generic earliest denominator, r=3/4: exact y fibres only y=3/4, forbidden here.")

axes=[]
for j in range(2):
    a,b = [univ(L.resultant(p,1-j),j) for p in (R0,R1)]
    assert [a.degree(),b.degree()]==([262,450] if j==0 else [259,450])
    gs = [univ(D.resultant(p,1-j),j) for p in (S,T)]
    assert all(p.degree()==60 for p in gs)
    sing=gs[0].gcd(gs[1])
    P,tail=divmod(sing,L75**4)
    assert not tail and P.degree()==42 and P.gcd(P.derivative())==fmpq_poly([1])
    assert P(fmpq(3,4))!=0
    assert a.gcd(b)==(L75**18)*P**2
    axes.append(P)
P_r,P_y=axes
one=fmpq_poly([1])
assert P_r.gcd(univ(coord(D,1,6),0))==one
assert P_r.gcd(univ(m[0].resultant(m[1],1),0))==one
print("Both axes: regular gcd (z-3/4)^18 P42^2 and singular gcd (z-3/4)^4 P42.")
print("Finite singular matching guards: gcds of P42_r with lc_y(D) and Res_y(m0,m1) both one.")

def roots(p):
    pairs=p.complex_roots()
    assert len(pairs)==p.degree() and all(k==1 for _,k in pairs)
    ss=[z for z,k in pairs]
    assert all(z.imag.is_zero() or not z.imag.contains(0) for z in ss)
    assert all(not ss[a].overlaps(ss[b]) for a in range(len(ss)) for b in range(a))
    return ss

def prepare(p):
    data=p.to_dict()
    assert all(k==0 for i,j,k in data)
    return [[(j,v) for (u,j,k),v in data.items() if u==i]
             for i in range(p.degrees()[0]+1)]

def eval_at(pre, x, y):
    res=acb(0)
    yp=[y**j for j in range(max(j for row in pre for j,v in row)+1)]
    for row in reversed(pre):
        res*=x
        res+=sum(v*yp[j] for j,v in row)
    return res

ctx.prec=512
rs=sorted((z for z in roots(P_r) if z.imag.is_zero()),key=lambda z:float(z.real.mid()))
ys=sorted(roots(P_y)+[acb(fmpq(3,4))], key=lambda z:(float(z.real.mid()),float(z.imag.mid())))
assert len(rs)==10 and len(ys)==43
assert sum(z.imag.is_zero() for z in ys)==11
assert all(not ys[a].overlaps(ys[b]) for a in range(len(ys)) for b in range(a))
regular_polys=list(map(prepare,(L,R0,R1)))
sing_polys=list(map(prepare,(D,S,T)))
M,NW,Wm=[list(map(prepare,row)) for row in (m,n,w)]
strict=0
for i,x in enumerate(rs):
    possibilities=[]
    regular=[]
    for j,y_box in enumerate(ys):
        if all(eval_at(p,x,y_box).contains(0) for p in sing_polys):
            possibilities.append(j)
        if y_box.imag.is_zero():
            if all(eval_at(p,x,y_box).contains(0) for p in regular_polys):
                regular.append(j)
            else:
                strict+=1
    assert len(possibilities)==1 and possibilities==regular
    j,=possibilities
    y_box=ys[j]
    assert y_box.imag.is_zero()
    mv=[eval_at(p,x,y_box).real for p in M]
    nv=[eval_at(p,x,y_box).real for p in NW]
    wv=[eval_at(p,x,y_box).real for p in Wm]
    assert not mv[0].contains(0)
    z=mv[1]/mv[0]
    p=nv[1]-z*nv[0]
    assert not p.contains(0)
    zp=(nv[2]-z*nv[1])/p
    c=[wv[k+2]-(z+zp)*wv[k+1]+z*zp*wv[k] for k in range(3)]
    residual=c[0]*c[2]-c[1]**2
    assert not residual.contains(0)
    sign='+' if residual>0 else '-'
    print(f"{i:2d}: unique exact singular y box {j:2d}; "
          f"rank-one hull rejection {sign}  {residual.str(15)}")
assert strict==100
print("Exact matching eliminates all 10 regular survivors; 100 other real regular boxes rejected.")
print("The 10 singular pairs themselves fail the symmetric ordinary hull condition, both orders.")
