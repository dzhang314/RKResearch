#!/usr/bin/env python3
"""Exact whole-field exits at both physical plateaus, both scalar endpoints and the paired carrier clock."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sys
import argparse
from time import monotonic
import flint
F=flint.fmpq;P=flint.fmpq_poly;Z=flint.fmpz_poly
path=Path(__file__).resolve().parents[1]/'erk11-q10-dormant8-calibrated-carrier-clock'/'replay_erk11_dormant8_calibrated_carrier_clock.py'
ss=spec_from_file_location('erk11_calibrated',path);u=module_from_spec(ss);ss.loader.exec_module(u)
def setup(tag):
    I,G,Pi,q,op,gs=u.opposite_anchors()
    _,_,_,_,_,r0,r1,l0,l1,*_=I
    a,b=u.aa,u.bb;H,S,zD,zN,*_=I
    gs+=op+[a-2,b-2,2*a-1,1-2*b,2*S-H,2*zN-zD]
    A,B={'L':(a,1-a),'R':(1-b,b),'H':(F(1,2),F(1,2)),'0':(0,1),'1':(1,0)}[tag]
    LP,rn=u.raw_form(q,a,l0,l1)
    from math import comb
    qr=[sum(((-1)**j*comb(k,j)*q[k] for k in range(j,5)),u.zero0) for j in range(5)]
    RP,ln=u.raw_form(qr,b,r0,r1)
    L=LP[0]+LP[1]*A;R=RP[0]+RP[1]*B
    X,tx=u.strip(L,gs);Y,ty=u.strip(R,gs)
    print('two pole masks',tag, L.degrees(),R.degrees(),X.degrees(),Y.degrees(),tx,ty,flush=True)
    assert X.gcd(Y).total_degree()==0
    degree={'L':((52,41),(35,34)), 'R':((40,31),(47,44)), 'H':((51,41),(47,43)), '0':((51,41),(37,34)), '1':((40,33),(47,43))}
    trace={'L':([] ,[(9,(3,2)),(20,(10,7))]), 'R':([(1,(0,1)),(17,(11,10))],[]), 'H':([],[]), '0':([],[(7,(2,2)),(19,(8,7))]), '1':([(1,(0,1)),(16,(11,6))],[])}
    assert (X.degrees(),Y.degrees())==degree[tag] and (tx,ty)==trace[tag]
    return X,Y,I,G,gs,q
def inventory(X,Y,tag):
    A,B=map(u.ints,(X,Y));p=1152921504606847009
    assert u.native_eval_interpolate(u.as_arrays(A),u.as_arrays(B),p)==u.mpoly_result(A,B,p)
    z=u.norm(X,Y,'actual pole '+tag,cap=1800)
    assert z.degree()=={'L':3155,'R':3175,'H':4054,'0':3203,'1':3229}[tag]
    mu,fs=z.factor()
    a=Z([mu])
    for f,m in fs:a*=f**m
    assert a==z
    print('pole result',tag,'factorization',[(v.degree(),m,str(F(v[v.degree()-1],v[v.degree()])) if v.degree()<=16 else '') for v,m in fs],flush=True)
    return fs
def exact_fibres(tag,X,Y,I,G,gs,q,fs):
    H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,*_=I
    def key(f,m):
        d=f.degree()
        return (d,m,F(f[d-1],f[d]) if d in [4,12] and m<=2 else 0)
    ff={key(f,m):f for f,m in fs}
    j=G[4]
    short={
      'L':[
        ((12,1,F(-1442,275)),S,'S',1,(41,34),(29,19),(40,34)),
        ((12,1,F(-1244,275)),j,'J0',1,(41,34),(37,7),(40,34)),
        ((15,1,0),S-u.aa*H,'S-aH',1,(41,34),(23,18),(40,34)),
        ((4,2,F(-2)),None,'-',0,(40,32),(23,4),(40,32)),
        ((4,2,F(-8,5)),u.bb,'b',2,(41,34),(17,16),(39,34)),
        ((11,2,0),None,'-',0,(39,33),(41,36),(39,32)),
        ((12,9,0),zD,'zD',3,(41,34),(23,8),(38,34)),
        ((8,130,0),H,'H',13,(41,34),(17,8),(28,34))],
      'R':[
        ((11,1,0),None,'-',0,(30,43),(41,36),(30,43)),
        ((4,2,F(-2)),None,'-',0,(30,42),(29,8),(30,42)),
        ((4,2,F(-8,5)),u.bb,'b',2,(31,44),(17,16),(29,44)),
        ((12,2,F(-1442,275)),S,'S',1,(31,44),(29,19),(30,44)),
        ((12,2,F(-1244,275)),j,'J0',1,(31,44),(37,7),(30,44)),
        ((15,2,0),S-u.aa*H,'S-aH',1,(31,44),(23,18),(30,44)),
        ((12,12,0),zD,'zD',3,(31,44),(23,8),(28,44)),
        ((8,130,0),H,'H',10,(31,44),(17,8),(21,43))],
      'H':[
        ((4,2,F(-2)),None,'-',0,(40,41),(23,4),(40,41)),
        ((4,2,F(-8,5)),u.bb,'b',2,(41,43),(17,16),(39,43)),
        ((11,2,0),None,'-',0,(39,42),(41,36),(39,42)),
        ((12,2,F(-1442,275)),S,'S',1,(41,43),(29,19),(40,43)),
        ((12,2,F(-1244,275)),j,'J0',1,(41,43),(37,7),(40,43)),
        ((15,2,0),S-u.aa*H,'S-aH',1,(41,43),(37,8),(40,43)),
        ((12,12,0),zD,'zD',3,(41,43),(23,8),(38,43)),
        ((8,169,0),H,'H',13,(41,43),(17,8),(28,43))],
      '0':[
        ((12,1,F(-1442,275)),S,'S',1,(41,34),(29,19),(40,34)),
        ((12,1,F(-1244,275)),j,'J0',1,(41,34),(37,7),(40,34)),
        ((15,1,0),S-u.aa*H,'S-aH',1,(41,34),(23,18),(40,34)),
        ((4,2,F(-2)),None,'-',0,(40,32),(23,4),(40,32)),
        ((4,2,F(-8,5)),u.bb,'b',2,(41,34),(17,16),(39,34)),
        ((11,2,0),None,'-',0,(39,33),(41,36),(39,33)),
        ((12,9,0),zD,'zD',3,(41,34),(23,8),(38,34)),
        ((8,130,0),H,'H',13,(41,34),(17,8),(28,34))],
      '1':[
        ((11,1,0),None,'-',0,(32,42),(41,36),(32,42)),
        ((4,2,F(-2)),None,'-',0,(32,41),(23,4),(32,41)),
        ((4,2,F(-8,5)),u.bb,'b',2,(33,43),(17,16),(31,43)),
        ((12,2,F(-1442,275)),S,'S',1,(33,43),(29,19),(32,43)),
        ((12,2,F(-1244,275)),j,'J0',1,(33,43),(37,7),(32,43)),
        ((15,2,0),S-u.aa*H,'S-aH',1,(33,43),(23,18),(32,43)),
        ((12,12,0),zD,'zD',3,(33,43),(23,8),(30,43)),
        ((8,130,0),H,'H',10,(33,43),(17,8),(23,43))]}[tag]
    (line,d57,big)={'L':(108,6,1480),'R':(96,6,1448),'H':(144,9,1785),'0':(108,6,1528),'1':(96,6,1502)}[tag]
    assert set(ff)=={i[0] for i in short}|{(1,line,0),(57,d57,0),(big,1,0)}
    assert len(fs)==len(ff)==11 and ff[1,line,0]==Z([0,1])
    def place(f,p,a0,b0):
        assert flint.fmpz(p).is_prime() and int(f[f.degree()])%p
        K,a,b,rd,ev,sp=u.residue(p,a0,b0);f0=K([int(c%p) for c in f.coeffs()])
        assert f0.degree()==f.degree() and f0(a)==0 and f0.derivative()(a)!=0
        return K,a,b,ev,sp,int(f0.derivative()(a))
    for k,guard,s,t,exact,(p,a0),rd in short:
        f=ff[k];f0=u.monic(P(f.coeffs()))
        K,a,b,ev,sp,df=place(f,p,a0,0)
        cv,_,gcd=u.number_field(f0);x,y=map(cv,(X,Y))
        assert (len(x)-1,len(y)-1)==exact
        xp,n=(x,[]) if guard is None else u.powerset_saturate(x,cv(guard),f0,gcd)
        assert n==[1]*t
        x0,y0=u.cf_spec(xp,K,a,p),u.cf_spec(y,K,a,p)
        assert x0.degree()==len(xp)-1 and (x0.degree(),y0.degree())==rd and x0.gcd(y0).degree()==0
        print('exact small pole field',tag,k,'removed',s,t,'exact b degrees',exact,
          'simple place',(p,a0,df),'retained residue degrees',rd,flush=True)
    f=ff[57,d57,0];f0=u.monic(P(f.coeffs()))
    K,a,b,ev,sp,df=place(f,17,6,4)
    U,V=map(sp,(X,Y));lin=K([-b,1])
    A,E,d,m,dgs,score={
      'L':(Y,r0,2,2,[600,596],9),'R':(Y,r0,2,3,[786,782,776],15),
      'H':(X,l0,3,3,[880,873,874],4),'0':(Y,r0,2,2,[612,608],14),
      '1':(X,r0,2,2,[618,614],7)}[tag]
    Zg=sp(E)
    assert [U.degree(),V.degree(),Zg.degree()]==[X.degrees()[1],Y.degrees()[1],E.degrees()[1]]
    assert U.gcd(V)==lin**d and Zg.derivative()(b)!=0
    dA=A;degrees=[]
    for i,degree in enumerate(dgs):
        w=u.norm_as_rational(dA,E,'live-geometric-slope transfer '+tag+' derivative '+str(i))
        assert w.degree()==degree and (w%f0).is_zero()
        ax=sp(dA)
        assert ax.gcd(Zg)==lin
        degrees.append(ax.degree())
        dA=dA.derivative('b')
    assert len(dgs)==m and int(sp(dA)(b))==score!=0
    print('complete repeated pole fibre',tag,(17,6,4),'primary/selected anchor multiplicities',(d,m),
        'derivatives (field, guard, selected order)',(df,int(Zg.derivative()(b)),score),
        'auxiliary anchor degrees in residue',degrees,flush=True)
    f=ff[big,1,0]
    (p,a0,b0),cf={'L':((29,13,8),[3,18,15,24,19]),'R':((67,52,2),[57,30,39,31,31]),
                 'H':((41,4,15),[10,3,19,8,12]),'0':((41,31,39),[12,11,40,3,3]),
                 '1':((47,15,36),[33,23,11,25,26])}[tag]
    K,a,b,ev,sp,df=place(f,p,a0,b0)
    U,V=map(sp,(X,Y))
    assert (U.degree(),V.degree())==(X.degrees()[1],Y.degrees()[1]) and U.gcd(V)==K([-b,1])
    Q=K([ev(f) for f in q]);assert list(map(int,Q.coeffs()))==cf
    print('entire regular pole field',tag,big,(p,a0,b0,df),'second pool',Q,flush=True)
    ordinary(tag,K,a,b,Q)

def ordinary(tag,K,a,b,Q):
    X=K.gen();Y=1-X;d=1-b
    zero=K([0])[0];one=K([1])[0]
    _,_,(s,z,rho,eta,D8,AL,AR,l0,l1,r0,r1,_,_,sm)=u.model(K,a,b)
    def own(w,l,r,T):
        A,B,C,D,E=u.inv_shape(K,w,(l,r),T);tau=D/E
        p=w*(A+(X-w/2)*(C*tau-B))
        h=-2*(X-w/2)*(w*l-(l-r)*X+tau*X*(X-w))/(w*w*l)
        return p,h
    p,hl=own(a,l0,l1,Q);pr,hr=own(b,r0,r1,Q(Y));pr,hr=pr(Y),hr(Y)
    kap=p(z)/pr(z);assert kap!=0 and p==kap*pr
    xi={'L':a,'R':d,'H':one/2,'0':zero,'1':one}[tag]
    assert p.degree()==pr.degree()==1 and p(xi)==0 and Q(xi)!=0
    xl=Q(0)-(Q(0)+l0*Q(a)/l1)*X/a;xr=Q(1)-(Q(1)+r0*Q(d)/r1)*Y/b
    assert Q-p*X**2*(a-X)/a==xl*hl and Q-p*Y**2*(X-d)/(b*kap)==xr*hr
    E=xl*xr;U=(E(z)/p(z)*(X-s)-E(s)/p(s)*(X-z))/(z-s)
    lam=E[2]-p[1]*U[1];assert E-p*U==lam*(X-s)*(X-z)
    gam=sm*Q(z)/(a*b*kap*E(z));O=X*(X-1)*(X-a)*(X-d)
    def it(f):return sum((f[i]/(i+1) for i in range(f.degree()+1)),zero)
    assert rho*Q(s)==-it(O*Q) and rho==-O(s)/D8
    out=[]
    for x,f in [(a,-a*a/2),(d,-b*b/(2*kap))]:
        v,r=divmod(O,X-x);assert r.is_zero()
        V=it(v*Q)-rho*Q(s)/(x-s)
        A=Q(x)-f*p(x);h=hl(x)*hr(x)*(x-s)*(x-z);m=f*V/(x*(x-1))
        N=gam*p(x)*A+m*h;T=m*Q(x)*A
        out.append(tuple(map(int,(N,T,lam*N-T))))
    data=tuple(map(int,(kap,lam,gam,s,z,eta)))
    want={'L':((12,16,10,21,28,22),[(13,5,0),(2,26,6)]),
          'R':((1,39,45,49,28,11),[(18,27,5),(12,66,0)]),
          'H':((25,19,30,17,31,32),[(36,36,33),(33,36,17)]),
          '0':((35,25,39,22,37,33),[(21,8,25),(11,0,29)]),
          '1':((26,30,34,20,28,32),[(8,18,34),(24,35,27)])}[tag]
    assert (data,out)==want
    print('actual pole and nonzero numerator',int(xi),int(Q(xi)),
          'actual data (conversion,lambda,Gamma,s,z,eta)',data,
          'ordinary triples (N,T,score)',out,flush=True)

def main():
    sys.set_int_max_str_digits(0)
    assert flint.__version__=='0.9.0'
    ap=argparse.ArgumentParser();ap.add_argument('--side',choices=['L','R','H','0','1','all'],default='all')
    opt=ap.parse_args()
    for tag in ('L','R','H','0','1'):
        if opt.side not in (tag,'all'):continue
        t=monotonic();A,B,I,G,gs,q=setup(tag)
        fs=inventory(A,B,tag);exact_fibres(tag,A,B,I,G,gs,q,fs)
        print('all full',tag,'pole fields excluded in %.1f s'%(monotonic()-t),flush=True)
if __name__=='__main__':main()
