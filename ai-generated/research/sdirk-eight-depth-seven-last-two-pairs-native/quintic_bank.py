"""The two true squared quintics, on top of the original six-row suffix mass calibration."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'sdirk-eight-double-one-two-mass-pencil-native'))
import mass_bank as prior
from mass_bank import Q,Z,D,T,Y,f,iv,SROOT,g,Z0,one,dot,padd,pmul,scale,ev,inte,pp,degbits,fld,sp
def run():
    y,x,nu,r,C,mu,q,data,e,a,m,un,*_=prior.run()
    u=[2*g*g,-4*g,one]
    h=[-g,one];L=padd(pmul([5*g,-one],u),scale(h,4*g*g));l2=pmul(L,L)
    ac=[f(40320**2*inte([Z0]*k+l2,0)+12*40320*sum((w*z**k*ev(L,z) for z,w in zip(x,nu)),Z0))for k in range(2)]
    F=[]
    for k,c in enumerate(ac):
        row=scale(pp(m),c)
        for i in range(5):row=padd(row,scale(pmul(un[i],pp(m[:i]+m[i+1:])),f(36*x[i]**k*nu[i]**2)))
        F.append(row)
    from flint import nmod_poly as N
    F97=[N(list(map(sp,v)),97) for v in F];assert [a.degree() for a in F97]==[5,5] and F97[0].gcd(F97[1])==1
    print('both literal squared quintics at 97,35',[list(map(int,v)) for v in F97],'; unit gcd; this alone is NOT our transfer',flush=True)
    print('largest input (degree,num coefficient bits,den denominator bits)',max(degbits(v) for t in F for v in t),flush=True)
    return y,x,nu,r,C,mu,q,data,e,a,m,un,L,ac,F
