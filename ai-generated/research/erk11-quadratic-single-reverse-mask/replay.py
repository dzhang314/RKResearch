"""Exact one-mask replay; prior two-mask scalar axes are reused as a sibling."""
from pathlib import Path
import runpy

assert __debug__
prior = Path(__file__).resolve().parents[1] / "erk11-quadratic-double-reverse-mask" / "replay.py"
g = runpy.run_path(str(prior))
model, integral, primitive = (g[k] for k in ("model","integral","primitive"))
univ, gcd3, spec = (g[k] for k in ("univ","gcd3","spec"))
prepare, evaluate = (g[k] for k in ("prepare","eval_at"))
F, UP, r0, y0, X, Y, L75 = (g[k] for k in ("fmpq","fmpq_poly","r0","y0","X","Y","L75"))
rs,ys=g["rs"],g["ys"]
P_r,P_y=g["axes"]

def build(r,y,Q):
    m,n,w,D,S,T,L,R0,_=model(r,y,Q)
    W=Q*Y*(Y-y)
    J=integral(W)-primitive(W)
    h=Q*X*(X-r)
    lj=[integral(J*h,j) for j in range(2)]
    B=integral(J*primitive(h))
    C0,C1=[D*w[j+2]-S*w[j+1]+T*w[j] for j in range(2)]
    H=C0*(B+lj[1])-C1*lj[0]
    E0=(C0*w[2]-C1*w[1])*B-m[1]*H
    E1=(-C0*w[1]+C1*w[0])*B+m[0]*H
    R2=D*E0**2+S*E0*E1+T*E1**2
    return m,n,w,D,S,T,L,R0,R2,B

r=y=F(3,4)
_,_,_,D,S,T,L,R0,R2,_=build(r,y,2*(r0-2)*Y**2+3*y*Y-r0*y*y)
assert gcd3([univ(p,0) for p in (L,R0,R2)])==UP([1])
assert gcd3([univ(p,0) for p in (D,S,T)])==UP([1])
print("One-mask earliest exceptional width r=y=3/4: both exact gcds in t are 1.")

r,y=r0,y0
A=6*r*r-16*r+12
E=A-6*y*y
N=2*A+6*y*(2*r-3)
Q=12*(2*r-3+2*y)*Y**2+3*E*Y-N*y
m,n,w,D,S,T,L,R0,R2,B=build(r,y,Q)
assert R2%D==0
R2=R2//D
assert R2%D!=0 and R2.degrees()==(34,34,0) and B.degrees()==(5,5,0)
rr=UP([0,1])
rect0=L75**18*P_r**2*(rr-F(3,2))**4*(UP([6,-8,3])/3)**6
rect1=L75**18*P_y**2*rr**22
assert all(g[nm]==p for nm,p in zip(("D","S","T"),(D,S,T)))
for j,pred in enumerate((rect0,rect1)):
    a,b=[univ(L.resultant(p,1-j),j) for p in (R0,R2)]
    assert [a.degree(),b.degree()]==([262,488] if j==0 else [259,488])
    assert a.gcd(b)==pred
print("One-mask regular r gcd: (r-3/4)^18 P42_r^2 (r-3/2)^4 (r^2-8r/3+2)^6.")
print("One-mask regular y gcd: (y-3/4)^18 P42_y^2 y^22. The excluded r quadratic has negative discriminant.")
for val,pivot in ((F(3,4),L75**3),(F(3,2),rr)):
    pols=[univ(spec(p,0,val),1) for p in (L,R0,R2)]
    assert gcd3(pols)==pivot
print("Specialized regular r=3/4 forces y=3/4; r=3/2 forces y=0.")

# Previously excluded y=0 is not included. The prior 43 y boxes contain all
# remaining complex singular candidates as well as the real regular candidates.
sing=list(map(prepare,(D,S,T)))
reg=list(map(prepare,(L,R0,R2)))
Bprep=prepare(B)
total_strict=0
for i,x in enumerate(rs):
    good_j=[j for j,y_box in enumerate(ys) if all(evaluate(p,x,y_box).contains(0) for p in sing)]
    new_j=[]
    for j,y_box in enumerate(ys):
        if not y_box.imag.is_zero():
            continue
        if all(evaluate(p,x,y_box).contains(0) for p in reg):
            new_j.append(j)
        else:
            total_strict+=1
    assert len(good_j)==1 and good_j==new_j
    j,=good_j
    val=evaluate(Bprep,x,ys[j]).real
    assert not val.contains(0)
    print(f"{i:2d}: exact singular y box {j:2d}; zero-u-charge rejection "
          f"{'+' if val>0 else '-'} {val.str(15)}")
assert total_strict==100
print("All 10 regular survivors exactly singular; 100 other real regular boxes strictly rejected.")
print("At each singular pair the live-u case fails the prior symmetric hull, and the zero-u case fails B.")
