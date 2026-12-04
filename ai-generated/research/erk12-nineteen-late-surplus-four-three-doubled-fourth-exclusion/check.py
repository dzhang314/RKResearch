"""Exact characteristic-zero local multiplicities and one projective reduction."""
from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq
from functools import reduce
C=fmpq_mpoly_ctx.get(('u','t','S','y','X'),'lex')
u,t,S,y,X=C.gens();cc=C.constant; Q=fmpq
pU=u*u+t*t-Q(10,11);pT=t**4-Q(10,11)*t*t+Q(5,33)
one=cc(1)
def red(f):return (f%pU)%pT
def mul(*args):return reduce(lambda f,g:red(f*g),args,one)
def ev(f,z):return red(f.compose(u,t,S,y,z))
def at(f,z):
 g=cc(0)
 for c in reversed(split(f,2)):g=red(g*z+c)
 return g
def iny(f,z):return red(f.compose(u,t,S,z,X))
def div(f,g):
 q,r=divmod(f,g)
 assert r.is_zero(),(f.degrees(),g.degrees(),r.degrees())
 return red(q)
def integ(f):return C.from_dict({(i,j,s,y,x+1):v/(x+1) for (i,j,s,y,x),v in f.terms()})
def split(f,j):
 d=f.degrees()[j]
 return [C.from_dict({tuple(0 if k==j else v for k,v in enumerate(es)):c for es,c in f.terms() if es[j]==i}) for i in range(d+1)]
def bezrt(f,g):
 f=split(f,4);g=split(g,4);f += [cc(0)]*(4-len(f));g += [cc(0)]*(4-len(g))
 B=lambda j,i:mul(f[j],g[i])-mul(f[i],g[j])
 a,b,c,d,e,h=B(1,0),B(2,0),B(3,0),B(2,1)+B(3,0),B(3,1),B(3,2)
 return red(mul(a,mul(d,h)-mul(e,e))-mul(b,mul(b,h)-mul(c,e))+mul(c,mul(b,e)-mul(c,d)))
def kinv(v):
 assert not v.is_zero() and all(i<=0 for i in v.degrees()[2:])
 v1=v.compose(-u,t,S,y,X);h=mul(v,v1)
 h1=h.compose(u,-t,S,y,X); k=mul(h,h1)
 k1=k.compose(t,u,S,y,X); det=mul(k,k1)
 assert det.is_constant() and not det.is_zero()
 return red(mul(v1,h1,k1)/det.leading_coefficient())
def divmon(f,g,j):
 # division in K[S] or K[S,y], including polynomial coefficients in other vars
 if g.is_zero():raise ZeroDivisionError()
 if f.is_zero():return f
 cs=split(f,j);ds=split(g,j);m=len(ds)-1;n=len(cs)-1
 assert n>=m,(j,n,m)
 ans=[cc(0)]*(n-m+1)
 ib=None
 if all(d<=0 for d in ds[-1].degrees()[2:]): ib=kinv(ds[-1])
 for k in range(n,m-1,-1):
  val=cs[k]
  if val.is_zero():continue
  c=mul(val,ib) if ib is not None else divmon(val,ds[-1],2)
  ans[k-m]=c
  for i in range(m):cs[k-m+i]-=mul(c,ds[i])
 assert all(v.is_zero() for v in cs[:m]),('bad-div',j,g.degrees(),f.degrees(),next(v.degrees() for v in cs[:m] if not v.is_zero()))
 v=(u,t,S,y,X)[j]
 return sum((p*v**i for i,p in enumerate(ans)),cc(0))
def syldet(f,g,j,n,m):
 ff=split(f,j);gg=split(g,j)
 ff+= [cc(0)]*(n+1-len(ff));gg+= [cc(0)]*(m+1-len(gg))
 # columns increasing unknown y powers; overall sign immaterial
 d=n+m
 rows=[]
 for i in range(m):rows.append([cc(0)]*i+ff+[cc(0)]*(m-1-i))
 for i in range(n):rows.append([cc(0)]*i+gg+[cc(0)]*(n-1-i))
 cache={0:one}
 for i,row in enumerate(rows):
  nxt={}
  for mask,vv in cache.items():
   for k,p in enumerate(row):
    if mask>>k&1 or p.is_zero():continue
    nm=mask|(1<<k)
    val=mul(vv,p); neg=(mask>>(k+1)).bit_count()%2
    nxt[nm]=nxt.get(nm,cc(0))+(-val if neg else val)
  cache=nxt
 return cache[(1<<d)-1]
nodes=[cc(Q(1,2)),(1+t)/2,(1-t)/2,(1+u)/2,(1-u)/2]
def hor(f,j,x):
 v=cc(0)
 for a in reversed(split(f,j)):v=red(v*x+a)
 return v
def multpoint(f,s0,targets,m):
 h=f
 for a in range(m):
  g=hor(h,2,s0)
  for b in range(m-a):
   assert all(hor(g,3,z).is_zero() for z in targets),('multiplicity failed',a,b)
   g=g.derivative(3)
  h=h.derivative(2)
def go(idx):
 be,ee=[(0,1),(1,0),(1,2),(1,3)][idx]; beta,eps=nodes[be],nodes[ee]
 roots=[r for i,r in enumerate(nodes) if i not in [be,ee]]
 s=beta/2;si=kinv(s);A=-mul(*(s*X-r for r in roots))
 H=X**2*(2-X);w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
 d=ev(A,S); hh=ev(H,S); P=mul(hh,A)
 J2=div(P-mul(d,H),X-S); L=split(J2,4)[-1];j2=ev(J2,cc(2));J=J2*(X-2)
 assert j2==mul(S**2,ev(A,cc(2)))
 ell=j2*(-X+Q(4,3))+div(j2-J2,X-2)/3
 B=divmon(mul(j2,d,w0)+mul(j2*w1-ell,P),J2,4)
 w02=ev(w0,cc(2));L4=mul(L,L,L,L); dl=mul(j2,j2,w02,L4);dd=mul(d,dl)
 Y=[]
 dY=mul(S**6,S-2,L4)
 for N in [X*(X-2)*(X-1)*J2, X**2*(X-2)**2,X**3*(X-2)**2,-w0]:
  I=integ(N);I2=ev(I,cc(2));ip=mul(div(I,X**2),div(j2-J2,X-2))
  for k in (5,4,3,2):
   lc=split(ip,4)[-1] if ip.degrees()[4]==k else cc(0)
   ip=mul(L,ip)-mul(lc,X**(k-2),J2)
  assert ip.degrees()[4]<=1
  c0=mul(j2,w02,ip)+mul(J2,-mul(I2,ev(ell,cc(2))-j2*ev(w1,cc(2)),L4)-mul(w02,ev(ip,cc(2))))
  pp=divmon(-mul(dd,I)-mul(P,c0)+mul(j2,L4,I2,B,J2),J,4)
  num=mul(ev(P,y),mul(dd,I)+mul(P,c0))+mul(P,-mul(j2,L4,I2,J2,ev(B,y))+mul(J,ev(pp,y)))
  YY=divmon(div(num,X-y),J2,4)
  Y.append(divmon(YY,dY,2))
 F=Y[3];G=Y[2]-y*Y[1];K=(y-S)*Y[0]-mul(d,y*(y-1),Y[1])
 LC=[cc(0)]*3
 for r in roots:
  j,k=[z for z in roots if z!=r]
  val=mul(r,r,r-eps,r-eps,mul(r,si)-S)
  for z in (j,k):
   val=mul(val,ev(H,mul(z,si)),z-s*y,z-s*X)
  for level,c in enumerate([mul(j,k),-j-k,one]):LC[level]+=mul(val,c)
 t0=(1-beta)/2; pv=-mul(*(1-t0*X-z for z in roots))
 EE=div(4*pv-mul(ev(pv,cc(2)),X*(3*X**2-15*X+20)),X-2)
 E=split(ev(EE,mul(1-X,kinv(t0))),4);E+=[cc(0)]*(3-len(E))
 l0=mul(LC[1],E[0])-mul(LC[0],E[1]);l1=mul(LC[2],E[0])-mul(LC[0],E[2]);l2=mul(LC[2],E[1])-mul(LC[1],E[2])
 CG=mul(l0,l2)-mul(l1,l1)
 ay=ev(A,y)
 qr=div(mul(ev(B,y),ev(P,cc(2)))-mul(ev(P,y),ev(B,cc(2))),y-2)
 qr=divmon(qr,S**4*(S-2),2)
 def ordinary(g):
  rr=divmon(bezrt(F,g),d,2)
  for k in range(2):rr=divmon(rr,ay,3)
  return divmon(rr,qr,3)
 U=ordinary(G);V=ordinary(K)
 M=divmon(syldet(F,CG,4,3,4),mul(d,d),2)
 for i in range(4):M=divmon(M,ay,3)
 assert [(f.degrees()[2],f.degrees()[3]) for f in [U,M,V]]==[(2,7),(4,8),(11,10)]
 for r in roots:
  rr=mul(r,si);assert hor(U,2,rr).degrees()[3]==7
  for f,k in [(U,2),(M,4),(V,4)]:multpoint(f,rr,[rr],k)
 from flint import nmod_mpoly_ctx
 pp=1021; ppctx=nmod_mpoly_ctx.get(('S','y'),pp);rs,yy=ppctx.gens()
 ts=[z for z in range(pp) if (33*z**4-30*z*z+5)%pp==0]
 t0=ts[0];u0=next(z for z in ts if (11*(t0**2+z**2)-10)%pp==0)
 def finite(f):
  D={}
  for (i,j,k,l,m),c in f.terms():
   val=int(c.numerator)*pow(int(c.denominator),-1,pp)*pow(u0,i,pp)*pow(t0,j,pp)%pp
   D[k,l]=(D.get((k,l),0)+val)%pp
  return ppctx.from_dict(D)
 u0pol,m0pol,v0pol=map(finite,(U,M,V))
 old=u0pol.resultant(v0pol,1);mix=u0pol.resultant(m0pol,1)
 assert mix.degrees()[0]==44 and old.degrees()[0]<=97
 common=old.gcd(mix);locked=finite(d)**8
 assert locked.degrees()[0]==24 and (common*locked.leading_coefficient()-locked*common.leading_coefficient()).is_zero()
 print('orbit',idx,'finite harmonic parameter: projection degrees',mix.degrees()[0],old.degrees()[0],'; forced common degree',common.degrees()[0])

from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import isqrt
def run_infinity(p):
    assert all(p % n for n in range(2,isqrt(p)+1))
    k=fq_default_ctx(p,2,'q'); C=fq_default_poly_ctx(k); X=C.gen(); Z=C.zero(); F=lambda n:k(int(n)%p)
    def exact(f,g):
        q,r=divmod(f,g); assert r.is_zero();return q
    def integ(f): return C([F(0)]+[v/(i+1) for i,v in enumerate(f.coeffs())])
    def ip(xs,vs):
        t=Z
        for i,(x,v) in enumerate(zip(xs,vs)):
            a=C([v])
            for j,y in enumerate(xs):
                if j!=i:a=a*(X-y)/(x-y)
            t+=a
        return t
    def resultant(f,g):
        a,b=f.degree(),g.degree()
        if min(a,b)<0:return F(0)
        if not b:return g[0]**a
        if a<b:return (-1)**(a*b)*resultant(g,f)
        r=f%g
        if r.is_zero():return F(0)
        return (-1)**(a*b)*g[b]**(a-r.degree())*resultant(g,r)
    def interp_seq(vs):
        new=list(vs)
        out=Z; step=C.one()
        for i in range(len(vs)):
            if i:step=step*(X-i+1)/i
            out+=new[0]*step
            new=[b-a for a,b in zip(new,new[1:])]
        return out
    fixed=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    base=[F(i) for i in range(p) if fixed(F(i)).is_zero()]
    rms=lambda f:[r for r,rep in f.roots() for _ in range(rep)]
    H=X**2*(2-X);w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
    assert len(base)==5 and fixed.degree()==5
    counts=[]
    def mixed(f,g,n,m):
        a,b=f.degree(),g.degree()
        if a<n and b<m:return F(0)
        assert a<=n and b<=m
        v=resultant(f,g)
        if a<n:v*=((-1)**m*g[m])**(n-a)
        if b<m:v*=f[n]**(m-b)
        return v
    for beta,eps in permutations(base,2):
        comp=[r for r in base if r!=beta and r!=eps]
        rho=-C.one()
        for r in comp:rho*=X-r
        s=beta/2; P=rho(s*X)/(s**3);b=F(2);v=(F(1)-beta)/2
        pv=rho(1-v*X); E=exact(4*pv-pv(2)*X*(3*X**2-15*X+20),X-2)((1-X)/v)
        assert E.degree()==2
        head=P-H
        aa=rms(head)
        assert head.degree()==2 and len(aa)==2 and aa[0]!=aa[1] and all(a not in [F(0),F(1),b] for a in aa)
        for a,h in [(aa[0],aa[1])]:
            J2=(X-h)*(X-a);J=J2*(X-b)
            line=ip([h,a],[w1(h)+w0(h)/P(h),w1(a)+w0(a)/P(a)])
            B=exact(w0+(w1-line)*P,J2)
            qb0=(line(b)-w1(b))/w0(b);qb1=J2(b)/w0(b)
            assert P.degree()==3 and B.degree()<=3 and not P(a).is_zero() and not w0(b).is_zero()
            parts=[]
            for N in (X**2*(X-2)**2,X**3*(X-2)**2,-w0):
                I=integ(N)
                c0=ip([h,a,b],[-I(h)/P(h),-I(a)/P(a),-qb0*I(b)])
                c1=ip([h,a,b],[F(0),F(0),-qb1*I(b)])
                D=exact(-I-P*c0-B*c1,J)
                parts.append((exact(I+P*c0,J2),exact(P*c1,J2),P*(X-b),D))
            def calc(y):
                yy=[exact(P(y)*ef+B(y)*et+D(y)*eu,X-y) for ef,et,eu,D in parts]
                f=yy[2];g=yy[1]-y*yy[0]
                L=[Z,Z,Z]
                for r in comp:
                    j,k=[w for w in comp if w!=r]
                    coeff=r**2*(r-eps)**2
                    term=C([coeff])
                    for u0 in [j,k]:term=term*(u0-s*h)*(u0-s*a)*(u0-s*y)*(u0-s*X)
                    for i,d in enumerate([j*k,-j-k,F(1)]):L[i]=L[i]+term*d
                a0=L[1]*E[0]-L[0]*E[1];a1=L[2]*E[0]-L[0]*E[2];a2=L[2]*E[1]-L[1]*E[2]
                cg=a0*a2-a1**2
                assert all(v.degree()<=3 for v in yy) and cg.degree()<=4
                return [mixed(f,g,3,3),mixed(f,cg,3,4)]
            vals=[calc(F(i)) for i in range(23)]
            R=[interp_seq([v[j] for v in vals[:n+1]]) for j,n in enumerate((15,20))]
            assert all(r(i)==vals[i][j] for j,r in enumerate(R) for i in (21,22))
            RR=[exact(r,P**2) for r in R]
            
            assert [v.degree() for v in RR]==[9,14] and RR[0].gcd(RR[1]).degree()==0
            counts.append(1)
    assert len(counts)==20
    print('quadratic leading-drop: all 20 fixed pairs have full degree 9/14 coprime projections')

if __name__=='__main__':
 for i in range(4):go(i)
 run_infinity(1021)
 print('Doubled abscissa at 4,5 excluded in both stationary classes.')
