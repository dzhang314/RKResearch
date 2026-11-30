"""Simple exterior ninth with all actual reads exact in the original tower."""
import importlib.util
from pathlib import Path
from flint import arb as B
D=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location("prior_exact_ninth_linear_system",D/"dirk14-eight-old-literal-copy-overlap-nine"/"replay.py")
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
F=m.F
def raw(a,b):return sum(x*y for x,y in zip(a,b))

def main():
    D,C,ns,Pn,N,rest,ll,*_=m.derive()
    G=m.gcd(rest,m.derivative(rest))
    assert G.deg()==2
    pole=m.gcd(D,rest)
    assert pole.deg()==3 and m.gcd(G,D).deg()==0
    linear=rest.div(D*G**2)
    assert linear.deg()==1
    t=-linear[0]/linear[1]
    assert rest==D*G**2*linear and N(t)==0
    tt=m.ba(t)
    assert B("102.51189")<tt<B("102.51191")
    dD=D(t);cC=C(t)
    for v in [dD,cC,G(t),m.H6(t)]:
        assert v and 0 not in m.ba(v)
    assert all(abs(tt-m.ba(a))>100 for a in m.ys)
    droot=m.derivative(N)(t)/(dD*cC*cC)
    assert B(18478)<m.ba(droot)<B(18480)
    k6,k7,ds,eta=[p(t)/cC for p in ns]
    h=Pn(t)/(dD*cC)
    assert B(25340)<m.ba(h)<B(25344)
    den=m.H6(t)*h-t*eta
    assert 0 not in m.ba(den)
    mu=eta/den
    assert B(".02148")<m.ba(mu)<B(".02149")
    s=lambda p:m.lpoly*p[3]+m.P*p[4]+m.C*p[5]
    row=[p.J()(t)+h*s(p)(t)-k6*p(m.ys[6])-k7*p(m.ys[7])-ds*p(t) for p in ll]+[k6,k7,ds]
    aa=m.aas+[row]
    yy=m.ys+[t]
    hh=m.hs+[h]
    L=m.L
    gg=[L(0),L(m.Q0(1,6)),*([L(0)]*7)]
    U=1+m.Z*mu
    assert all(m.ba(U(y))>0 for y in yy)
    T=[U*p-m.H6*(mu*p[5]) for p in m.T8]
    assert all(p.deg()<=5 for p in T)
    yg=lambda j:[y**j for y in yy]
    mh=lambda j:[y**j*h for y,h in zip(yy,hh)]
    for i,a in enumerate(aa):
        assert len(a)==i+1
        y,h0,g=yy[i],hh[i],gg[i]
        want=[y,y*y/2,y**3/3+g,y**4/4+3*g/2+m.lpoly(y)*h0,
              y**5/5+9*g/5+m.P(y)*h0,y**6/6+2*g+m.C(y)*h0,
              y**7/7+15*g/7+T[0](y)*h0/U(y)]
        assert [raw(a,yg(j)) for j in range(7)]==want
        assert raw(a,gg)==g/2+h0
        assert [raw(a,mh(j)) for j in range(4)]==[
            m.Q(y)*h0,m.R(y)*h0,T[1](y)*h0/U(y),T[2](y)*h0/U(y)]
    print("Degree-eight actual numerator divided exactly by D times G^2 leaves one linear factor.")
    print("Simple positive exterior ninth",tt.str(18),"raw E0 slope",m.ba(droot).str(14),
          "h",m.ba(h).str(12),"mu",m.ba(mu).str(12),flush=True)
    print("All 108 original reads verified exactly in the initial two-quadratic tower; no scalar attachment.")
if __name__=="__main__":
    main()
