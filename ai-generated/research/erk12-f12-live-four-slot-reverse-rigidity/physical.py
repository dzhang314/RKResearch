"""Original tableau check of the four-site determinant, no scaled fit or new order assertion."""
import os,sys
from pathlib import Path
root=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
sys.path.insert(0,str(root/"erk12-f12-moving-earlier-contact-twelve-marks-nineteen-eleven"))
from tableau import build
from flint import arb
def main():
    _,_,d=build()
    c=d["c"];t5=1-c[5];tt=[(1-x)/t5 for x in c[:6]]
    # build records the original eta and first unnormalized stage rows. Get the certified
    # signed physical lambda from the identical circuit rather than inventing a contact mass.
    from raw_bound import solve
    H,_=solve();ee=[a/(v*t5**2) for a,v in zip(d["alpha"][:6],H["lam"][:6],strict=True)]
    O=arb(1);u,w,x=tt[4],tt[3],tt[2];eu,ew=ee[4],ee[3]
    b=(eu/u+O/2)/(u-1);a=-O/2-b
    def P(y):return a/2+b*y/3
    def ell(y):return P(O)/(a+b)+(y-1)/(u-1)*(u*P(u)/(a+b*u)-P(O)/(a+b))
    k=b*a*a/(3*(a+b*u));lam=ell(w)/k
    assert all(0 not in z for z in (a,b,k,ell(w),P(w)))
    assert 0 in ew*ell(w)-w*w*P(w) and (ew*ell(w)-w*w*P(w)).rad()<arb('1e-25')
    M=[[v/t5 for v in row[:6]]for row in H['M'][:6]]
    chi=[f-a*y-b*y*y for y,f in zip(tt,ee,strict=True)]
    F1=[y*(y-u)*(y-1)-lam*h for y,h in zip(tt,chi,strict=True)]
    F2=[(y-w)*h for y,h in zip(tt,chi,strict=True)]
    for row in (F1,F2):
        for i in (2,3,4,5):
            ev=sum(row[j]*M[j][i]for j in range(6))
            assert 0 in ev and ev.rad()<arb("1e-25")
    def p1(y):return (u+lam*a)/2+(-u-1+lam*b)*y/3+y*y/4
    def p2(y):return w*a/2+(w*b-a)*y/3-b*y*y/4
    nodes=tt[3:6];e=ee[3:6]
    def interp(p):
        from math import prod
        return sum(-h*h*p(h)/v*prod((x-z)/(h-z)for j,z in enumerate(nodes)if j!=i)
                   for i,(h,v)in enumerate(zip(nodes,e,strict=True)))
    D=p1(x)*interp(p2)-p2(x)*interp(p1)
    formula=a*(x-1)*(x-u)*(x-w)**2/(24*P(w))
    assert 0 not in D and 0 in D-formula and (D-formula).rad()<arb('1e-25')
    print("On the certified 19-stage matrix, both original null inputs times the raw block vanish on all four last nonterminal columns.")
    print("Their extrapolated-quadratic determinant at the fourth such clock:",D.str(12))
    print("Both quadratic reverse rows therefore cannot hold; no unrestricted ERK12 bound changes.")
if __name__=="__main__":main()
