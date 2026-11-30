"""Exact moving-prefix identities. Only the symbolic 1-parameter u join and
the named quadratic-field example are replayed; the generic square is the
short scalar integration identity in README, not a big resultant."""
from pathlib import Path
import sys
import sympy as S

HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent
sys.path.insert(0,str(RESEARCH/"dirk13-eighteen-repeated-pair-real"))
import data as d
Q=S.Rational
r,x=S.symbols("r x")
simp=S.cancel
u=simp(-(r*r+r)/(r*r-4*r+1))
g1=Q(1,6)
g2=-g1
de=g2-g1
lam=3*(r-1)*(r-2)
hr=r**3/(36*(r-1))
hd=de*(r-Q(1,2))/lam
hu=simp(u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/
        (36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u)))
td=Q(1,2)-de/(r-1)
tr=de/(r*(r-1))
diag=simp((g2/2+hd-g1*td)/de)
tap=6*hr
dr=r/2-tap/r
Pr=simp((tap+dr*r**4-r**5/5)/hr)
Pd=simp((td+tr*r**4-Q(1,5)-Q(9,5)*g2)/hd)
Qr=dr
Qd=simp(diag+tr*hr/hd)
Pm=simp(Pd+(x-1)*(Pr-Pd)/(r-1))
Qm=simp(Qd+(x-1)*(Qr-Qd)/(r-1))
col=[]
for z in (1,r,u):
    card=simp((x/z)*S.prod((x-t)/(z-t) for t in (1,r,u) if t!=z))
    P=S.Poly(card,x,domain=S.QQ.frac_field(r))
    col.append(simp(P.integrate().eval(u)+lam*hu*P.nth(3)))
rep=simp((hu-g1*col[0])/de)
row=[col[0]-rep,col[1],rep,col[2]]
assert simp(sum(v*t**4 for v,t in zip(row,(1,r,1,u)))-u**5/5-hu*Pm.subs(x,u))==0
assert simp(sum(v*t for v,t in zip(row,(0,hr,hd,hu)))-hu*Qm.subs(x,u))==0
print("Literal symbolic u join: both originally surplus fourth-power and H reads vanish over Q(r).")

P,M,_T,Y=d.P,d.M,d.T,d.K1
V=d.VQ+d.PX(d.Kap)-_T(P)
W=d.R+d.PX(d.Kap)-_T(Y*P)
A=Y*V-W
assert V.degree()==1 and W.degree()<=3
a0=(P.integrate()-P*V).exquo(M)
b1=((Y*P).integrate()-P*W).exquo(M)
c2=(M.integrate()+P*_T(M)).exquo(M)
assert a0.degree()==0 and a0.nth(0)!=0 and P.gcd(M)==Y
B=b1-Y*a0
om=d.PX(1+V.nth(1))
assert a0*_T(M)==V**2-om*A
assert a0*(c2-V)==-2*a0*V-om*B
G=a0*A+B*V
K=G.exquo(Y)
assert K.degree()==2 and K.monic()==d.q5
assert a0*(a0*A*A-B*(c2-V)*A+B*B*_T(M))==G*G
if d.Full!=M*M*(a0*A*A-B*(c2-V)*A+B*B*_T(M)):
    raise AssertionError("The exact factored polynomial must reproduce predecessor Full, not just its roots")
print("On the source: exact constant and quadratic quotients are live in Q(k).")
print("The unsquared quadratic is exactly the monic source q5; the expanded predecessor Full agrees coefficientwise.")
