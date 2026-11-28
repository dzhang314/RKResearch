#!/usr/bin/env python3
"""Exact dormant-8/active-9 equal-clock slope atlas. Requires python-flint 0.9.0."""
import flint
from time import monotonic
from itertools import permutations, count
F=flint.fmpq
P=flint.fmpq_poly
C=flint.fmpq_mpoly_ctx.get(('a','b','s'))
a,b,s=C.gens()
zero=C.from_dict({})
one=C.from_dict({(0,0,0):1})
d=1-b; Y=1-s
W=s*s*(s-a)**2
V=(1-s)**2*(s-d)**2
N=[[3,-32,108,-144,66],[-32,388,-1404,1956,-924],[108,-1404,5316,-7644,3696],
   [-144,1956,-7644,11256,-5544],[66,-924,3696,-5544,2772]]
def dot(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
def prim(f):return C.from_dict({(i,j,k+1):c/(k+1) for (i,j,k),c in f.to_dict().items()})
def it(f,shift=0):
 o={}
 for (i,j,k),c in f.to_dict().items():o[(i,j,0)]=o.get((i,j,0),0)+c/(k+shift+1)
 return C.from_dict(o)
def L(t):return [t**(j+1) for j in range(5)]
def R(t):return [(1-t)*t**j for j in range(5)]
def qdiv(p,g):
 q,r=divmod(p,g)
 assert r.is_zero()
 return q
C2d=flint.fmpq_mpoly_ctx.get(('a','b'))
aa,bb=C2d.gens()
one0=C2d.from_dict({(0,0):1})
zero0=C2d.from_dict({})
def dcol(f,k=0):
 return C2d.from_dict({(i,j):v for (i,j,h),v in f.to_dict().items() if h==k})
def fs(poly,u,v,n):
 return sum((dcol(poly,i)*u**i*v**(n-i) for i in range(n+1)),zero0)
def dv(f):
 if f.degrees()[1]!=0:print(f.degrees());assert False
 a0=f.to_dict()
 return P([a0.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rowdot(L,R):return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),zero0)
def gcdgeo(f,known):
 for t in known:
  while True:
   h=f.gcd(t)
   if h.total_degree()==0:break
   f=f//h
 return f
qp=P
def monic(f):
    return f/f[f.degree()]


def number_field(F):
    F=monic(F)
    qone=qp([1])
    qzero=qp()
    def trim(xs):
        while xs and xs[-1].is_zero():
            xs.pop()
        return xs
    def inv(x):
        r,s=F,x
        y,z=qzero,qone
        while not s.is_zero():
            h,v=divmod(r,s)
            r,s=s,v
            y,z=z,(y-h*z)%F
        assert r.degree()==0 and r[0]!=0
        return (y/r[0])%F
    def rem(f,g):
        out=f[:]
        i=inv(g[-1])
        while len(out)>=len(g):
            shift=len(out)-len(g)
            c=(out.pop()*i)%F
            for j in range(len(g)-1):
                out[shift+j]=(out[shift+j]-c*g[j])%F
            trim(out)
        return out
    def gcd(f,g):
        while g:
            f,g=g,rem(f,g)
        assert f
        c=inv(f[-1])
        return [(x*c)%F for x in f]
    def from_biv(f):
        c=f.to_dict()
        na,nd=f.degrees()
        return trim([qp([c.get((i,j),0) for i in range(na+1)])%F for j in range(nd+1)])
    def at_biv(f,v):
        z=qzero
        for u in reversed(from_biv(f)):
            z=(z*v+u)%F
        return z
    return from_biv,at_biv,gcd


def residue(p,a0,b0):
    C=flint.fmpz_mod_poly_ctx(p)
    r=lambda q:int(q.numerator)*pow(int(q.denominator),-1,p)%p
    a=C([a0])[0]
    b=C([b0])[0]
    z=C([0])[0]
    def ev(f):
        return sum((r(c)*a**i*b**j for (i,j),c in f.to_dict().items()),z)
    def spec(f):
        v=[z]*(f.degrees()[1]+1)
        for (i,j),c in f.to_dict().items():v[j]+=r(c)*a**i
        return C(v)
    return C,a,b,r,ev,spec


def good_A(F,p,a0):
    assert flint.fmpz(p).is_prime()
    C,a,b,red,ev,spec=residue(p,a0,0)
    f=C([red(q) for q in monic(F).coeffs()])
    assert f.degree()==F.degree() and f(a)==0 and f.derivative()(a)!=0
    return int(f.derivative()(a))


def divide_monic(R,H,F):
    assert H and H[-1]==qp([1])
    n=len(R)-len(H)
    assert n>=0
    r=R[:]
    out=[qp() for _ in range(n+1)]
    while len(r)>=len(H):
        k=len(r)-len(H)
        q=r.pop()
        out[k]=q
        for j in range(len(H)-1):
            r[j+k]=(r[j+k]-q*H[j])%F
        while r and r[-1].is_zero():r.pop()
    assert not r
    return out


def powerset_saturate(Q,guard,F,gcd):
    loops=[]
    while len(Q)>1:
        H=gcd(Q,guard)
        if len(H)==1:break
        loops.append(len(H)-1)
        Q=divide_monic(Q,H,F)
    return Q,loops


def cf_spec(f,K,z,p):
    def red(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
    return K([K([red(c) for c in v.coeffs()])(z) for v in f])


class Rq:
    __slots__=('n','d')
    def __init__(self,n=0,d=None,red=True):
       if type(n)==int or isinstance(n,F):n=one0*n
       if d is None:d=one0
       if type(d)==int or isinstance(d,F):d=one0*d
       assert not d.is_zero()
       if n.is_zero():n,d=zero0,one0
       elif red and d.total_degree()>0:
          h=n.gcd(d)
          if h.total_degree()>0:n,d=n//h,d//h
       self.n,self.d=n,d
    @classmethod
    def wrap(cls,f):
       return f if isinstance(f,Rq) else Rq(f)
    def __repr__(self):return str((self.n.degrees(),self.d.degrees()))
    def __add__(self,v):
       t=Rq.wrap(v); g=self.d.gcd(t.d)
       u,v=self.d//g,t.d//g
       return Rq(v*self.n+u*t.n,u*t.d)
    __radd__=__add__
    def __neg__(self):return Rq(-self.n,self.d,False)
    def __sub__(self,v):return self+-Rq.wrap(v)
    def __rsub__(self,v):return Rq.wrap(v)+-self
    def __mul__(self,v):
       t=Rq.wrap(v)
       if self.n.is_zero() or t.n.is_zero():return Rq()
       h=self.n.gcd(t.d);j=t.n.gcd(self.d)
       return Rq((self.n//h)*(t.n//j),(self.d//j)*(t.d//h),False)
    __rmul__=__mul__
    def __truediv__(self,v):
       t=Rq.wrap(v)
       return self*Rq(t.d,t.n,False)
    def __rtruediv__(self,v):return Rq.wrap(v)/self
    def __pow__(self,n):return Rq(self.n**n,self.d**n,False)

def rqdot(L,R):
    return 210*sum((L[i]*N[i][j]*R[j] for i in range(5) for j in range(5)),Rq(0))


def geometry():
    p=prim(W); q=it(V)-prim(V)
    H,C1,C2,J,I0,I1,I2=map(dcol,[it(p*V),it(s*p*V),it(s*W*q),it(p*q),
                                    it(W*V),it(s*W*V),it(s*s*W*V)])
    zD=H*I1-C2*I0; zN=H*I2-C2*I1; S=C2*zD-H*zN
    g=[aa,bb,aa-(1-bb),H,J,zD,S,C2,H-C2,
       C2-aa*H,C2-(1-bb)*H,zN-aa*zD,zN-(1-bb)*zD]
    aa0,bb0=Rq(aa),Rq(bb)
    u=Rq(C2,H); dd=1-bb0
    pu=u**3*(6*u**2-15*aa0*u+10*aa0**2)/30
    ellA=[aa0**(i+1) for i in range(5)]
    d0=[Rq(1)]+[Rq(0)]*4
    da=[(i+1)*aa0**i for i in range(5)]
    e0=[Rq(1)]*5
    ed=[dd**i-(bb0*i*dd**(i-1) if i else Rq(0)) for i in range(5)]
    L8=[u**(i+1)-30*pu*ellA[i]/aa0**5 for i in range(5)]
    r0,r1=rqdot(L8,e0),rqdot(L8,ed)
    R11=[r0*w-r1*v for w,v in zip(ed,e0)]
    l0,l1=rqdot(d0,R11),rqdot(da,R11)
    A_L=rqdot(ellA,R11)
    dr=[]
    for rr,rd in zip(R(s),R(d)):
        Q=qdiv(b**5*rr-30*q*rd-b**5*(1-s),(1-s)**2)
        dr.append(Rq(fs(Q,zN,zD,3),bb**5*zD**3))
    K=rqdot(d0,e0)*rqdot(da,ed)-rqdot(d0,ed)*rqdot(da,e0)
    right=tuple(gcdgeo(t.n,g) for t in [r0,r1,rqdot(L8,dr)])
    left=tuple(gcdgeo(t.n,g) for t in [l0,l1,A_L])
    for j,Xs in enumerate([right,left]):
        assert [v.degrees() for v in Xs]==[[(11,6),(11,10),(23,20)],[(8,7),(10,7),(9,9)]][j]
        assert Xs[0].gcd(Xs[1]).total_degree()==0
        print(['right','left'][j], 'exact slope equations', [v.degrees() for v in Xs], flush=True)
    return right,left,g,K.n
def exact_br(F,ls,guards,ids):
    F=monic(F);bs,e,gg=number_field(F)
    AA,*other=[bs(q) for q in ls]
    rm=[]
    for i in ids:
       AA,r=powerset_saturate(AA,bs(guards[i]),F,gg)
       rm.append((i,r))
    if len(AA)==1:return 'exact saturated entire',rm
    for p in count(17,2):
       if p>220:break
       if not flint.fmpz(p).is_prime():continue
       K=flint.fmpz_mod_poly_ctx(p)
       red=lambda x:int(x.numerator)*pow(int(x.denominator),-1,p)%p
       try:f=K([red(c) for c in F.coeffs()])
       except ValueError:continue
       if f.degree()!=F.degree():continue
       for a,j in f.roots():
          if j!=1:continue
          try:arr=[cf_spec(w,K,a,p) for w in [AA,*other]]
          except ValueError:continue
          if arr[0].degree()!=len(AA)-1:continue
          g=arr[0]
          for u in arr[1:]:g=g.gcd(u)
          if g.degree()==0:return 'whole unit',rm,p,int(a),int(f.derivative()(a)),[u.degree() for u in arr]
    return ('unresolved',rm,len(AA)-1)
def detn(M):
    d=len(M)
    return sum(((-1)**sum(i>j for h,i in enumerate(ids) for j in ids[h+1:])*
        product([row[x] for row,x in zip(M,ids)]) for ids in permutations(range(d))),M[0][0]*0)
def product(xs):
    z=1
    for x in xs:z=z*x
    return z
def eta_system(C,a,b):
    X=C.gen();Y=1-X;ze=C([0])[0];un=C([1])[0];d=1-b
    W=X**2*(X-a)**2;V=(1-X)**2*(X-d)**2
    def it(p,j=0):return sum((p[i]/(i+j+1) for i in range(p.degree()+1)),ze)
    def ip(p):return C([ze]+[p[i]/(i+1) for i in range(p.degree()+1)])
    P=ip(W);Q=it(V)-ip(V)
    H=it(P*V);CL=it(X*P*V);CR=it(X*W*Q);J=it(P*Q)
    I0,I1,I2=(it(W*V,i) for i in range(3))
    s=CR/H;z=(I2-s*I1)/(I1-s*I0)
    assert all(q!=0 for q in [a,b,s,1-s,s-a,s-d,z-a,z-d,z-s,J])
    Yz=1-z
    t=C.gen()
    one=C([un]);zero=C([ze])
    def dt(l,r):return 210*sum((l[i]*N[i][j]*r[j] for i in range(5) for j in range(5)),zero)
    D0=[one]+[zero]*4;Da=[one*((i+1)*a**i) for i in range(5)]
    E0=[one]*5;Ed=[one*(d**i-b*i*d**(i-1)) if i else one for i in range(5)]
    LA=[one*a**(i+1) for i in range(5)]
    RD=[one*(b*d**i) for i in range(5)];RS=[one*((1-s)*s**i) for i in range(5)]
    L8=[one*(s**(i+1)-P(s)*a**(i+1)/P(a)) for i in range(5)]
    r80,r81=dt(L8,E0),dt(L8,Ed)
    assert r80.is_zero() and r81.is_zero()
    R8=[q+t*r for q,r in zip(RS,RD)]
    D8=dt(L8,R8)
    LA0,LA1=dt(D0,R8),dt(Da,R8)
    L7=[LA0*w-LA1*v for w,v in zip(Da,D0)]
    r0,r1=dt(L7,E0),dt(L7,Ed)
    R11=[r0*w-r1*v for w,v in zip(Ed,E0)]
    l0,l1=dt(D0,R11),dt(Da,R11)
    A_L=dt(LA,R11); A_R=dt(L7,RD)
    Aq=X*(1-X)*(X-a)*(X-d)
    M=[[D8*it(Aq,i+j)-one*s**(i+j)*Aq(s) for j in range(5)] for i in range(3)]
    TR=[]
    rowZ=[]
    for i in range(5):
        e,rem=divmod(Y*X**i-Q*b*d**i/Q(d),Y*(Y-b))
        assert rem.is_zero()
        rowZ.append(one*e(z))
    ee=dt(L7,rowZ)
    for k in range(5):
       TR.append(ee*((b-Yz)*r1-Yz*r0*d**k)+r0*r1*z**k)
    print('s,z',int(s),int(z),'eta guards',[(label,[int(t) for t in v.coeffs()]) for label,v in [
      ('D8',D8),('L7 slope0',LA0),('L7 slope1',LA1),('R11 slope0',r0),('R11 slope1',r1),('L9 slope0',l0),('L9 slope1',l1)
    ]],flush=True)
    ll=LA0.gcd(LA1);kk=r0.gcd(r1);mm=l0.gcd(l1)
    assert ll.degree()==kk.degree()==mm.degree()==0
    assert all(x.degree()==1 for x in [D8,LA0,LA1,r0,r1,l0,l1])
    print('paired slope polynomial gcds',ll,kk,mm,flush=True)

    # The determinant cofactor of M|TR always has Δ8², since at most
    # one rank-one evaluation correction contributes to the moment minors.
    mat=M+[TR]
    qq=[]
    for j in range(5):
       Qp=(-1)**j*detn([r[:j]+r[j+1:] for r in mat])
       zz,rr=divmod(Qp,D8**2)
       assert rr.is_zero()
       qq.append(zz)
    print('eta raw degree bound3 coefficients', [s.degree() for s in qq],flush=True)
    def val(u,y):
       return sum((t*y**i for i,t in enumerate(u)),zero)
    def raw(Xq,w,l0,l1):
        h=w/2
        t=2*(l0*val(Xq,w)+l1*Xq[0])
        v=8*l0*l1*val(Xq,h)
        ww=w**3*l0*l1*Xq[4]
        B=-2*w*l1*Xq[0]
        A=w**3*l0*l1*(Xq[3]+3*w*Xq[4]/2)+v+(l0-l1)*t
        slope=t*A-ww*B
        return v*B-h*slope,slope
    from math import comb
    QY=[sum(((-1)**i*comb(j,i)*qq[j] for j in range(i,5)),zero) for i in range(5)]
    P0,P1=raw(qq,a,l0,l1)
    Q0,Q1=raw(QY,b,r0,r1)
    M=P0*Q1+P1*(Q0+Q1)
    assert M.degree()==18
    print('eta raw physical first-pool mark',M.degree(),[(f.degree(),n,f) for f,n in M.factor()[1]],flush=True)
    gg=[('D8',D8),('l0',l0),('l1',l1),('r0',r0),('r1',r1),('LA0',LA0),('LA1',LA1),('AL',A_L),('AR',A_R)]
    return M,qq,gg


def main():
    t=monotonic()
    right,left,G,K=geometry()
    fsides=[]
    for i,(A,B,D) in enumerate([right,left]):
        X=dv(A.resultant(B,'b'))
        Y=dv(A.resultant(D,'b'))
        Z=X.gcd(Y)
        Zf=[(monic(f),m) for f,m in Z.factor()[1]]
        assert (X.degree(),Y.degree(),Z.degree())==[(164,346,164),(124,135,101)][i]
        assert sorted((f.degree(),m) for f,m in Zf)==[[(1,24),(8,9),(11,1),(57,1)],[(8,4),(12,1),(57,1)]][i]
        fsides.append({f.degree():f for f,m in Zf})
        print('resultant degrees and factors',i,X.degree(),Y.degree(),[(f.degree(),m) for f,m in Zf],flush=True)
    R,L=fsides
    assert R[1]==P([0,1]) and R[8]==L[8] and R[57]==L[57]
    for i,h,S,g,expected in [
        (0,11,right,1,('whole unit',[(1,[1])],17,10,4,[5,10,20])),
        (0,8,right,3,('whole unit',[(3,[1,1,1])],17,8,16,[3,10,20])),
        (1,12,left,5,('whole unit',[(5,[1])],17,12,12,[6,7,9])),
        (1,8,left,3,('whole unit',[(3,[1,1])],17,8,16,[5,7,9]))]:
        result=exact_br(fsides[i][h],S,G,[g])
        assert result==expected
        print('whole post-saturation residue fibre',i,h,result,flush=True)
    A,B,D=left
    E=right[0]
    both=dv(A.resultant(E,'b')); F57=L[57]
    assert both.degree()==117 and (both%F57).is_zero()
    for p,a0,b0 in [(19,10,3),(73,27,47)]:
        C,a,b,red,ev,spec=residue(p,a0,b0)
        der=good_A(F57,p,a0)
        rr=list(map(spec,right))
        assert [x.degree() for x in rr]==[6,10,20]
        assert rr[0].derivative()(b)!=0 and rr[0].gcd(rr[1]).gcd(rr[2])==C([-b,C([1])[0]])
        assert ev(K)!=0
        assert [i for i,g in enumerate(G) if ev(g)==0]==([] if p==19 else [2])
        if p==19:
            ll=list(map(spec,left))
            assert [x.degree() for x in ll]==[7,7,9]
            assert ll[0].gcd(ll[1]).gcd(ll[2])==ll[0].gcd(rr[0])==C([-b,C([1])[0]])
            assert ll[0].derivative()(b)==16
        print('whole simple width ingress',p,a0,b0,der,int(rr[0].derivative()(b)),
              'cross derivative det',int(ev(K)),flush=True)
        m,qa,gs=eta_system(C,a,b)
        assert all(k.degree()<=3 for k in qa)
        print('eta leading unit',p,int(m[18]),flush=True)
        for f,h in m.factor()[1]:
            print('eta residue factor',f.degree(),h,f,
                  [(n,f.gcd(u).degree()) for n,u in gs if f.gcd(u).degree()],flush=True)
    print('seconds',monotonic()-t,flush=True)
if __name__=='__main__':
    main()
