#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from fractions import Fraction as Q
import sympy as S
import runpy
from flint import arb_poly,arb_mat,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-paid-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="39ac3637edc430c004edf63a02e204a5d36da981a47b441ede0a0fab92bc6145"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as check:
    A=runpy.run_path(str(D/"replay.py"))
assert check.getvalue()==(D/"expected.txt").read_text()
ctx.dps=355
U=A["U"]
L=U["v"]
B,wb=U["B"],U["wb"]
K,elt,old,Y,fit,ev,pol=[L[k]for k in ("K","elt","old","Y","fit","ev","pol")]
from exact_rows import calc,X as a,Y as b,Z as d
q=S.Rational
f,_,_,g5,_,_,_,_,a5,pivot=calc(q(2,3),q(3,4),q(4,3),False)
d5=S.cancel(a5[4][4].subs(d,g5))
fA,fB=(old(S.diff(f,x))for x in (a,b))
dA,dB=(old(S.diff(d5,x))for x in (a,b))
det=fA*dB-fB*dA
assert wb(det)>0 or wb(det)<0
assert old(d5)==K.zero and old(f)==K.zero
H,S1=L["H"],L["S0"]
yes=L["ys"][:5];ges=L["gs"][:5]
def shape(p,top):
    return sum((v.mul_ground(elt(p.nth(i)))for i,v in enumerate(L["ps"][:top+1])),pol(0))
r4=fit(yes[:4],ges[:4])
ell4=H-shape(r4,3)
assert ell4.degree()<=1
assert wb(ev(ell4,yes[-1]))>0 or wb(ev(ell4,yes[-1]))<0
print("The original fourth plus deflated fifth-self Jacobian is invertible at the literal first five; the fifth primitive pivot is live.")
r0=fit(yes,ges);r1=fit(yes,[g*y for g,y in zip(ges,yes)])
L0,L1=H-shape(r0,4),S1-shape(r1,4)
t6,k6=L["ys"][5],L["gs"][5]
u,v,st,tt,j0,j1=[ev(p,t6)for p in (r0,r1,L0,L1,r0.integrate(),r1.integrate())]
p2=tt-t6*st
p1=-tt*u-j1+st*v+t6*j0
p0=j1*u-j0*v
assert p0+p1*k6+p2*k6*k6==K.zero
assert wb(k6-u)>0 or wb(k6-u)<0
dk=p1+2*p2*k6
assert wb(dk)>0 or wb(dk)<0
d6=(k6*st-j0)/(k6-u)
assert d6==L["A"][5][5] and B("1.88")<wb(d6)<B("1.90")
print("The actual sixth two-mark quadratic has a simple real k6, live donor pivot and the true sixth self tap.")
F6=L["F6"];Y6=L["ys"][:6];G6=L["gs"][:6]
r0,r1,r2=[fit(Y6,[g*(y**j if j else K.one)for g,y in zip(G6,Y6)])for j in range(3)]
a5=elt(r0.nth(5));rho=elt(r1.nth(5))/a5
E=r1-r0.mul_ground(rho)
assert r2-r1.mul_ground(rho)==Y*E
U0,Ue=H-shape(r0,5),S1-H.mul_ground(rho)-shape(E,4)
c=ev(Ue,rho)
l,rem=(Ue-pol(K.to_sympy(c))).div(Y-pol(K.to_sympy(rho)))
assert rem.is_zero and l.degree()<=1
p1=elt(l.nth(1))
assert E.integrate()==l*E+r0.mul_ground(c)
q3=K.one+p1
piv=c-q3*rho*rho
assert wb(piv)>0 or wb(piv)<0
assert (Y*E).integrate().mul_ground(q3)==(Y-pol(l.nth(0)))*E.integrate()-r0.integrate().mul_ground(c)
# Check the exact interpolation identity at the resonant point with a formal
# affine parameter.  The proof in the note establishes the moving version.
L5=L["hull"](Y6[1:])
for z in (K.zero,K.one):
    # Clearing the affine denominator leaves an identity affine in z.
    la=pol(1)+Y.mul_ground(z)
    p0bar=la*L["ps"][5]-L5.mul_ground(z*elt(L["ps"][5].nth(4)))
    Q2bar=la*L["Q2"]-L5.mul_ground(z*elt(L["Q2"].nth(4)))
    p=lambda r: la*shape(r,4)+p0bar.mul_ground(elt(r.nth(5)))
    Qbar=Q2bar-la*S1.mul_ground(rho)-p(Y*E)
    left=Qbar.mul_ground(q3)
    right=(Y-pol(l.nth(0)))*la*Ue-(la*H-p(r0)).mul_ground(c)
    assert left==right and Qbar.degree()<=4
assert elt(L["Q2"].nth(4))-elt(r2.nth(5))*elt(L["ps"][5].nth(4))==L["q4"]
print("Exact affine mixed primitive transfer with no division by resonance.")



for k in ("mu","I","X","b","aa","solve","nz","small","mom","Xall","GG","lam","eta","w","U"):
    globals()[k]=A[k]

def mon_jac(n):
    mat=[[mu(i+j)for j in range(n)]+[-mu(i+n)]for i in range(n)]
    for k in range(n):
        a=mat[k][k]
        assert a
        mat[k]=[v/a for v in mat[k]]
        for j in range(n):
            if j!=k:mat[j]=[u-mat[j][k]*v for u,v in zip(mat[j],mat[k])]
    out=[r[-1]for r in mat]+[Q(1)]
    assert all(sum(x*mu(i+j)for i,x in enumerate(out))==0 for j in range(n))
    return arb_poly(list(map(B,out)))
J5,J6,J7=map(mon_jac,(5,6,7))
a=aa
d56=nz(J5(a)*J6(b)-J5(b)*J6(a));b6=nz(J6(b))
c5,c6=solve([[J5(x),J6(x)]for x in (a,b)],[-J7(x)for x in (a,b)])
num=J7+J6*c6+J5*c5
p,rr=U["divmon"](num,(X-a)*(X-b));p*=X
for t in rr:small(t)
for j in range(5):small(mom(p*(X-1)*(X-b)*(X-a)*X**j))
YX=J6*(1-X)
jk=-(YX.derivative())*(I/7)
small(jk[6]-1)
for j in range(6):small(mom(jk*X**(j+2)))
rhs=nz(mom(p.integral()*((X-1)*(X-b)*(X-a))**2))
pre=[*range(8),11,12,13]
full=[*pre,9]
def detrows(ks,n):
    return arb_mat([[Xall[i]**j for j in range(n)]+[GG[i]/lam(Xall[i]/eta)*Xall[i]**j for j in range(5)] for i in ks]).det()
dpre=nz(detrows(pre,6));dfull=nz(detrows(full,7))
assert B("7.3e-6")<b6<B("7.4e-6") and B("5.60e-7")<d56<B("5.61e-7")
assert B("-3.01e-7")<rhs<B("-3.00e-7")
assert abs(dpre)>B("4e-14") and abs(dfull)>B("2.9e-18")
F=((X-1)*(X-b)*(X-a))**2
V=[F.derivative(),X*F.derivative(),F]
assert abs(nz(arb_mat([[v(Xall[i])for i in (11,12,13)]for v in V]).det()))>0
print("Actual Jacobi rank guards, pre-anchor 11 and full reverse 12 squares, and live projected allocation square.")
print("Reference fixed old orientation strictly fails; four moving controls and the conditional selection ledger are not an order result.")
