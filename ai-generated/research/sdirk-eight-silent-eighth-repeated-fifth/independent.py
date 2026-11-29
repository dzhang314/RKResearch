"""Direct three-tap and dividing-difference-free terminal replay at 1201.
Shares only the separate two-hole packet's literal finite sampling utilities;
does not use the algebraic source graph or read any exact resultant/vectors.
"""
import importlib.util
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from hashlib import sha256
path=Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-two-holes-arithmetic'/'independent.py'
spec=importlib.util.spec_from_file_location('physical_arithmetic_twohole',path)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
p=m.p;inv=m.inv
def determinant(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
def moments(poly):
    return [sum(v*inv(1+i+j) for i,v in enumerate(poly))%p for j in range(5)]

def sample(g):
    x=1-g;c=x-g*m.u; k=m.k
    ell=lambda z:m.at(m.l4,(g*z)%p)
    L=m.line(m.a,m.b,ell(m.a)*inv(m.ha)%p,ell(m.b)*inv(m.hb)%p)
    H0=[z*pow(g,3-i,p)%p for i,z in enumerate(m.hcoef)]
    hi=moments(H0);ht=(2*m.at(H0,c)-k*m.at(H0,x))%p
    inner=[[],[],[]]
    for s in m.svals:
        ys,e,h4,ra,rt,C,delta0=m.head(s)
        D=(ell(s)-m.at(L,s)*h4)*inv(e)%p
        F=m.inter(ys,[(-D*z+ra*ell(y))%p for y,z in zip(ys,delta0)])
        inner[0].append(m.Syl(C,F,4,4))
        P=m.mull(m.mull([-g*m.a,1],[-g*m.b,1]),[-g*s,1])
        pi=moments(P); pc=m.at(P,c);px=m.at(P,x)
        minors=[[],[]]
        for y in ys:
            z=g*y
            I=[[(hi[j+2]-2*z*hi[j+1]+z*z*hi[j])%p, (pi[j+1]-z*pi[j])%p, (pi[j+2]-z*pi[j+1])%p] for j in range(3)]
            T=[(x-z)*(c-z)*ht,2*(x-z)*pc-k*(c-z)*px,2*c*(x-z)*pc-k*x*(c-z)*px]
            for i,v in enumerate((I[2],T)):minors[i].append(determinant(I[0],I[1],v)*pow(g,-2,p)%p)
        for i in range(2):
            inner[i+1].append(m.Syl(C,m.inter(ys,minors[i]),4,4))
    parents=[m.inter(m.svals,y) for y in inner]
    return tuple(m.Syl(parents[0],i,20,20)*pow(g,-24,p)%p for i in parents[1:])

def main():
    xs=list(range(1,1191)); rows=[sample(g) for g in xs]
    f=m.goffs(xs[:1017],[r[0] for r in rows[:1017]])
    q=m.goffs(xs[:1177],[r[1] for r in rows[:1177]])
    assert all((int(f(g)),int(q(g)))==r for g,r in zip(xs,rows))
    h,a,b=f.xgcd(q)
    assert (f.degree(),q.degree())==(1016,1176) and h==1 and f*a+q*b==1
    digest=sha256((';'.join(','.join(str(int(v)) for v in z.coeffs()) for z in (f,q,a,b))).encode()).hexdigest()
    print('direct fifth taps and two independent moment/rear minors, 1190 gamma samples; (p,t,u)=(1201,168,566)')
    print('degree 1016,1176; leading',f.leading_coefficient(),q.leading_coefficient(),'Bezout digest',digest)
if __name__=='__main__':main()
