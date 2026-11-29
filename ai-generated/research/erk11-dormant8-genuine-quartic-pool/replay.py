#!/usr/bin/env python3
"""Full original second response pool must have degree four. python-flint 0.9.0."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from time import monotonic
import flint
F=flint.fmpq;P=flint.fmpq_poly
path=Path(__file__).resolve().parents[1]/'erk11-q10-dormant8-calibrated-carrier-clock'/'replay_erk11_dormant8_calibrated_carrier_clock.py'
ss=spec_from_file_location('erk11_calibrated',path);u=module_from_spec(ss);ss.loader.exec_module(u)

def setup():
    I,M,Ts,D,G,Pi,q,LP,RP=u.core()
    assert q[4].degrees()==(29,25) and Pi.degrees()==(98,84)
    assert q[4].gcd(Pi).total_degree()==0
    return q[4],Pi,I,G,q

def inventory(A,Pi):
    a,b=map(u.ints,(A,Pi));p=1152921504606847009
    assert u.native_eval_interpolate(u.as_arrays(a),u.as_arrays(b),p)==u.mpoly_result(a,b,p)
    n=u.norm(A,Pi,'loss of actual second-pool leading coefficient',cap=1800)
    assert n.degree()==4784
    scalar,fs=n.factor();out=flint.fmpz_poly([scalar])
    for f,m in fs:out*=f**m
    assert out==n
    return fs

def verify(A,B,I,G,q,fs):
    H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,*_=I
    def key(z,m):
        d=z.degree()
        return (d,m,F(z[d-1],z[d]) if d==11 or (d==12 and m==3) else F(0))
    ff={key(z,m):z for z,m in fs}
    short=[
     ((4,3,F(0)),None,'none',0,(24,81),(23,4),(24,81)),
     ((12,3,F(-1442,275)),S,'S',1,(25,84),(29,19),(24,84)),
     ((12,3,F(-1244,275)),G[4],'J0',1,(25,84),(37,7),(24,84)),
     ((15,3,F(0)),S-u.aa*H,'S-aH',1,(25,84),(23,18),(24,84)),
     ((11,4,F(-1403,330)),u.bb,'b',1,(25,84),(17,1),(24,84)),
     ((11,4,F(-71,14)),None,'none',0,(24,81),(41,36),(24,81)),
     ((12,14,F(0)),zD,'zD',2,(25,84),(23,8),(23,84)),
     ((8,208,F(0)),H,'H',8,(25,84),(19,13),(17,83))]
    large={(1,192,F(0)),(57,12,F(0)),(36,2,F(0)),(18,2,F(0)),(1751,1,F(0))}
    assert len(fs)==len(ff)==13 and set(ff)==large|{z[0] for z in short}
    assert ff[(1,192,F(0))]==flint.fmpz_poly([0,1])
    print('all exact width factors',sorted(ff),flush=True)
    def place(z,p,a0,b0):
        assert flint.fmpz(p).is_prime() and int(z[z.degree()])%p
        K,a,b,red,ev,sp=u.residue(p,a0,b0)
        z0=K([int(c%p) for c in z.coeffs()])
        assert z0.degree()==z.degree() and z0(a)==0 and z0.derivative()(a)!=0
        return K,a,b,ev,sp,int(z0.derivative()(a))
    for key0,guard,name,t,ex,(p,a0),md in short:
        z=ff[key0];f=u.monic(P(z.coeffs()));K,a,b,ev,sp,df=place(z,p,a0,0)
        cv,_,gcd=u.number_field(f);X,Y=map(cv,(A,B));assert (len(X)-1,len(Y)-1)==ex
        Z,steps=(X,[]) if guard is None else u.powerset_saturate(X,cv(guard),f,gcd)
        assert steps==[1]*t
        x,y=u.cf_spec(Z,K,a,p),u.cf_spec(Y,K,a,p)
        assert x.degree()==len(Z)-1 and (x.degree(),y.degree())==md and x.gcd(y).degree()==0
        print('small field',key0,'removed',name,t,'exact',ex,'simple place',(p,a0,df),'residue',md,flush=True)
    for d,m,guard,name,deg,p,a0,b0 in [
            (18,2,l0,'left geometric slope 0',518,29,12,3),
            (36,2,l1,'left geometric slope 1',590,17,16,3),
            (57,12,r0,'right geometric slope 0',456,17,6,4)]:
        z=ff[(d,m,F(0))];f=u.monic(P(z.coeffs()))
        K,a,b,ev,sp,df=place(z,p,a0,b0)
        X,Y,E=map(sp,(A,B,guard));lin=K([-b,1]);mult=2 if d==57 else 1
        assert (X.degree(),Y.degree(),E.degree())==(25,84,guard.degrees()[1])
        assert X.gcd(Y)==lin**mult and E.derivative()(b)!=0
        cur=A;norms=[]
        for i in range(mult):
            r=u.norm_as_rational(cur,guard,name+' auxiliary, derivative '+str(i))
            assert r.degree()==[deg,452][i] and (r%f).is_zero()
            assert sp(cur).degree()==25-i and sp(cur).gcd(E)==lin
            cur=cur.derivative('b');norms.append(r.degree())
        assert sp(cur)(b)!=0
        print('full forbidden field',d,name,norms,'complete place, multiplicity',(p,a0,b0,mult),
              'derivatives (field, guard, first nonzero anchor)',tuple(map(int,(df,E.derivative()(b),sp(cur)(b)))),flush=True)
    z=ff[(1751,1,F(0))];p=41;a0,b0=20,4
    K,a,b,ev,sp,df=place(z,p,a0,b0)
    X,Y=map(sp,(A,B));lin=K([-b,1])
    assert (X.degree(),Y.degree())==(25,84) and X.gcd(Y)==lin
    Q=K([ev(v) for v in q]);assert list(map(int,Q.coeffs()))==[6,11,8,19]
    print('full degree-1751 field, simple place',(p,a0,b0,df),'degrees',(25,84),'true second cofactor',Q,flush=True)
    check_ordinary(K,a,b,Q)

def check_ordinary(K,a,b,Q):
    X=K.gen();Y=1-X;d=1-b;zero=K([0])[0]
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=u.model(K,a,b)
    def own(w,l0,l1,qu):
        U,W,T,A,B=u.inv_shape(K,w,(l0,l1),qu);tau=A/B
        line=w*(U+(X-w/2)*(T*tau-W))
        h=-2*(X-w/2)*(w*l0-(l0-l1)*X+tau*X*(X-w))/(w*w*l0)
        assert W==0
        return line,h
    P,hL=own(a,l0,l1,Q);R,hR=own(b,r0,r1,Q(Y));R,hR=R(Y),hR(Y)
    k=P(z)/R(z);assert k!=0 and P==k*R
    xL=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a;xR=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    assert Q-P*(X**2*(a-X)/a)==xL*hL and Q-P*(Y**2*(X-d)/(b*k))==xR*hR
    E=xL*xR;U=(E(z)/P(z)*(X-s)-E(s)/P(s)*(X-z))/(z-s)
    lam=E[2]-P[1]*U[1];assert E-P*U==lam*(X-s)*(X-z)
    gam=sm*Q(z)/(a*b*k*E(z));O=X*(X-1)*(X-a)*(X-d)
    def integ(f):return sum((f[i]/(i+1) for i in range(f.degree()+1)),zero)
    assert rho*Q(s)==-integ(O*Q) and rho==-O(s)/D8
    out=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*k))]:
        o,r=divmod(O,X-x);assert r.is_zero()
        V=integ(o*Q)-rho*Q(s)/(x-s)
        D=Q(x)-f*P(x);h=hL(x)*hR(x)*(x-s)*(x-z);m=f*V/(x*(x-1))
        N=gam*P(x)*D+m*h;T=m*Q(x)*D
        out.append(tuple(map(int,(N,T,lam*N-T))))
    scal=tuple(map(int,(k,lam,gam,s,z,eta)))
    assert scal==(12,30,15,5,25,37) and out==[(22,38,7),(27,11,20)]
    print('physical ordinates, actual dormant data',scal,'ordinary (N,T,residual)',out,flush=True)

def main():
    t=monotonic()
    assert flint.__version__=='0.9.0'
    A,B,I,G,q=setup();fs=inventory(A,B);verify(A,B,I,G,q,fs)
    print('Every q4=0 width excluded; elapsed %.1f s'%(monotonic()-t),flush=True)
if __name__=='__main__':main()
