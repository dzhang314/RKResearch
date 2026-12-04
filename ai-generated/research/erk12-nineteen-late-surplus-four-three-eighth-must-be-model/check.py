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
def check_fixed(idx):
 be,ee=[(0,1),(1,0),(1,2),(1,3)][idx]; beta,eps=nodes[be],nodes[ee]
 roots=[r for i,r in enumerate(nodes) if i not in [be,ee]]
 s=beta;si=kinv(s);A=-mul(*(s*X-r for r in roots))
 H=X**2*(2-X);w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
 d=ev(A,S); hh=ev(H,S); P=mul(hh,A)
 J2=div(P-mul(d,H),X-S); L=split(J2,4)[-1];j2=ev(J2,cc(2));J=J2*(X-2)
 assert j2==mul(S**2,ev(A,cc(2)))
 ell=j2*(-X+Q(4,3))+div(j2-J2,X-2)/3
 p2=ev(P,cc(2));q1=ev(J2,cc(1));pi=mul(cc(3),p2,j2,j2)
 LL=mul(cc(3),p2,j2,ell)+mul(-mul(4*d+p2,j2)-mul(cc(3),p2,ev(ell,cc(2))),J2)
 w01=ev(w0,cc(1));qtop=ev(LL,cc(1))-mul(pi,ev(w1,cc(1)));qbot=mul(pi,w01)
 L4=mul(L,L,L,L);dpre=mul(j2,L4);den=mul(dpre,p2,qbot,j2,q1)
 dY=mul(S**12,(S-2)**2,L4,q1)
 F=[]
 for N in [X*(X-2)*(X-1)*J2,(X-1)*X**2*(X-2)**2,-w0]:
  I=integ(N);I2=ev(I,cc(2));I1=ev(I,cc(1));ip=mul(div(I,X**2),div(j2-J2,X-2))
  for k in (5,4,3,2):
   lead=split(ip,4)[-1] if ip.degrees()[4]==k else cc(0)
   ip=mul(L,ip)-mul(lead,X**(k-2),J2)
  assert ip.degrees()[4]<=1
  t2=mul(-mul(dpre,d,I2)-mul(p2,ev(ip,cc(2))),qbot,q1)
  t1=mul(-mul(dpre,qtop,I1)-mul(qbot,ev(ip,cc(1))),p2,j2)
  cn=mul(ip,p2,qbot,j2,q1)+mul(J2,(X-1)*t2+(2-X)*t1)
  ff=divmon(mul(d,den,I)+mul(P,cn),J,4)
  F.append(divmon(ff,dY,2))
 LC=[cc(0)]*3
 for r in roots:
  j,k=[z for z in roots if z!=r]
  val=mul(r,r,r-eps,r-eps,mul(r,si)-S)
  for z in (j,k):
   val=mul(val,ev(H,mul(z,si)),z-2*s,z-s*X)
  for level,c in enumerate([mul(j,k),-j-k,one]):LC[level]+=mul(val,c)
 t0=(1-beta)/2; pv=-mul(*(1-t0*X-z for z in roots))
 EE=div(4*pv-mul(ev(pv,cc(2)),X*(3*X**2-15*X+20)),X-2)
 E=split(ev(EE,mul(1-X,kinv(t0))),4);E+=[cc(0)]*(3-len(E))
 l0=mul(LC[1],E[0])-mul(LC[0],E[1]);l1=mul(LC[2],E[0])-mul(LC[0],E[2]);l2=mul(LC[2],E[1])-mul(LC[1],E[2])
 CG=mul(l0,l2)-mul(l1,l1)
 f,g,h=F
 assert [(v.degrees()[2],v.degrees()[4]) for v in F]==[(3,3),(1,3),(1,3)]
 assert CG.degrees()[2]<=2 and CG.degrees()[4]==4
 Rs=[bezrt(f,g),bezrt(f,h),bezrt(g,h),syldet(f,CG,4,3,4),syldet(g,CG,4,3,4),syldet(h,CG,4,3,4)]
 T=[divmon(v,d,2) for v in Rs]
 for rr in roots:
  z=mul(rr,si)
  assert all(hor(hor(v,2,z),4,z).is_zero() for v in [*F,CG])
 from flint import nmod_poly
 pp=1021;ts=[z for z in range(pp) if (33*z**4-30*z*z+5)%pp==0]
 tv=ts[0];uv=next(z for z in ts if (11*(tv**2+z**2)-10)%pp==0)
 def finite(f):
  d=f.degrees()[2]; zs=[0]*(d+1)
  for (i,j,k,l,m),c in f.terms():
   assert l==m==0
   zs[k]=(zs[k]+int(c.numerator)*pow(int(c.denominator),-1,pp)*pow(uv,i,pp)*pow(tv,j,pp))%pp
  return nmod_poly(zs,pp)
 redT=list(map(finite,T));G=redT[0]
 for v in redT[1:]:G=G.gcd(v)
 assert G.degree()==0 and redT[2].degree()==3
 print('orbit',idx,'finite unused root: reduced projection degrees',*[v.degree() for v in redT],'; common degree',G.degree())

def roll(f,n):
 vals=split(f,4);assert len(vals)<=n+1
 return sum((mul(v,BETA**k,S**(n-k)) for k,v in enumerate(vals)),cc(0))
def quoX(f,g):
 cs=split(f,4);ds=split(g,4);n=len(ds)-1
 assert ds[-1]==one
 qs=[cc(0)]*max(0,len(cs)-n)
 for i in range(len(cs)-1,n-1,-1):
  v=cs[i];qs[i-n]=v
  if v.is_zero():continue
  for j in range(n):cs[i-n+j]-=mul(v,ds[j])
 return sum((z*X**i for i,z in enumerate(qs)),cc(0)),sum((z*X**i for i,z in enumerate(cs[:n])),cc(0))
def norm_saturation(f,Gs):
 def trim(cs):
  while cs and cs[-1].is_zero():cs.pop()
  return cs
 def mon(cs):
  return [mul(z,kinv(cs[-1])) for z in cs] if cs else cs
 def qr(a,b):
  assert b and b[-1]==one
  r=a.copy();m=len(b)-1;q=[cc(0)]*max(0,len(a)-m)
  for i in range(len(r)-1,m-1,-1):
   v=r[i];q[i-m]=v
   if v.is_zero():continue
   for j in range(m):r[i-m+j]-=mul(v,b[j])
  return trim(q),trim(r[:m])
 cc0=split(f,2)
 for gg in Gs:
  gis=mon(split(gg,2)); rem=qr(cc0,gis)[1]
  while 1:
   a,b=gis,mon(rem)
   while b:a,b=b,mon(qr(a,b)[1])
   if len(a)<=1:break
   cc0,re=qr(cc0,a);assert len(re)==0
   rem=qr(cc0,gis)[1]
 return sum((z*S**i for i,z in enumerate(cc0)),cc(0))
def check_moving(idx):
 global BETA
 be,ee=[(0,1),(1,0),(1,2),(1,3)][idx];beta,eps=nodes[be],nodes[ee];BETA=beta
 roots=[v for i,v in enumerate(nodes) if i not in (be,ee)]
 rho=-mul(*(X-v for v in roots));r0,r1=split(rho,4)[:2]
 pp=ev(rho,S*X);d=ev(pp,cc(1));p2=ev(pp,cc(2))
 w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
 L=d-S**3;B=r0+r1*S;J=(X-1)*(X-y)*(X-2);dl=3*p2*(y-2)**2
 el=-p2*(3*y-7)*(X-1)*(X-2)+(4*d+p2)*(y-2)*(X-1)*(X-y)
 qbot=mul(dl,roll(w0,5));qtop=roll(el,2)-mul(dl,roll(w1,2))
 den=mul((y-1)*(y-2)**2,S-beta,S*y-beta,2*S-beta,p2,qbot)
 ret=[];rems=[]
 for N in [mul(X*(X-2)*(X-1)*(X-y),S*X-beta),mul(S*X-beta,X**2*(X-2)**2),-w0]:
  I=integ(N);n1=ev(I,cc(1));na=ev(div(I,X**2),y);n2=ev(I,cc(2));nu=roll(I,6)
  c=-mul(divmon(den,(y-1)*(S-beta),3),n1,(X-y)*(X-2),S*X-beta)
  c+=mul(divmon(den,(y-1)*(y-2)**2*(S*y-beta),3),na,(X-1)*(X-2),S*X-beta)
  c-=mul(divmon(den,mul(2-y,2*S-beta,p2),3),n2,d,(X-1)*(X-y),S*X-beta)
  c-=mul(divmon(den,mul(qbot,beta-S,beta-S*y,beta-2*S),3),qtop,nu,J)
  f,rem=quoX(mul(d,den,I)+mul(pp,c),J)
  ret.append(f);rems.append(rem)
 LC=[cc(0)]*3
 for rr in roots:
  j,k=[z for z in roots if z!=rr]
  v=mul(rr,rr,rr-eps,rr-eps)
  for z in (j,k):v=mul(v,z-S,z-S*y,z-2*S,z-S*X)
  for m,cn in enumerate([mul(j,k),-j-k,one]):LC[m]+=mul(v,cn)
 t0=(1-beta)/2;pv=-mul(*(1-t0*X-v for v in roots));E=split(ev(div(4*pv-mul(ev(pv,cc(2)),X*(3*X**2-15*X+20)),X-2),mul(1-X,kinv(t0))),4)
 E+=[cc(0)]*(3-len(E))
 l0=mul(LC[1],E[0])-mul(LC[0],E[1]);l1=mul(LC[2],E[0])-mul(LC[0],E[2]);l2=mul(LC[2],E[1])-mul(LC[1],E[2])
 CG=mul(l0,l2)-mul(l1,l1)
 bterm=mul(r0,L)
 def reduceT(f):
  a=cc(0);b=cc(0)
  for v in reversed(split(f,3)):a,b=v+mul(b,bterm),a+mul(b,B)
  return a+b*y
 def prod(v,w):
  f=split(v,3)+[cc(0)]*2;g=split(w,3)+[cc(0)]*2
  a=mul(f[0],g[0]);c=mul(f[1],g[1]);return a+mul(c,bterm)+y*(mul(f[0],g[1])+mul(f[1],g[0])+mul(c,B))
 def trans(f,n):
  a=cc(0)
  for i,c in enumerate(split(f,3)):
   a+=mul(c,red(L**(n-i)),y**i)
  return reduceT(a)
 for rem in rems:assert trans(rem,max(0,rem.degrees()[3])).is_zero()
 n=max(f.degrees()[3] for f in ret);fy=mul(p2,S-beta,2*S-beta,L,L,L)
 F=[divmon(trans(f,n),fy,2) for f in ret];CG=divmon(trans(CG,CG.degrees()[3]),mul(d,d),2)
 def syl(f,g,n,m):
  ff=split(f,4);gg=split(g,4);ff+=[cc(0)]*(n+1-len(ff));gg+=[cc(0)]*(m+1-len(gg))
  cache={0:one}
  for i in range(m+n):
   row=ff if i<m else gg;off=i if i<m else i-m;nxt={}
   for mask,q in cache.items():
    for j,w in enumerate(row):
     k=off+j
     if mask>>k&1 or w.is_zero():continue
     nm=mask|(1<<k);val=prod(q,w)
     nxt[nm]=nxt.get(nm,cc(0))+(-val if (mask>>(k+1)).bit_count()%2 else val)
   cache=nxt
  return cache[(1<<(m+n))-1]
 # The first and second control suffice; add a second mixed projection if a modular prime is unlucky.
 f,g,h=F

 R=[syl(g,h,3,3),syl(g,CG,3,4)]
 gg=[S,S-beta,2*S-beta,d,p2,roll(w0,5),L,L-B-r0,mul(L,beta,beta)-mul(B,beta,S)-r0*S**2]
 picks=[]
 for z in R:
  a,b=split(z,3);n=mul(a,a)+mul(B,a,b)-mul(bterm,b,b)

  v=norm_saturation(n,gg);picks.append(v)
 from flint import nmod_poly
 pp=1021;ts=[z for z in range(pp) if (33*z**4-30*z*z+5)%pp==0]
 tt=ts[0];uu=next(z for z in ts if (11*(tt**2+z**2)-10)%pp==0)
 def project(f):
  c=[0]*(f.degrees()[2]+1)
  for (i,j,k,y,x),v in f.terms():c[k]=(c[k]+int(v.numerator)*pow(int(v.denominator),-1,pp)*pow(uu,i,pp)*pow(tt,j,pp))%pp
  return nmod_poly(c,pp)
 proj=list(map(project,picks))
 assert any(z.degree()==v.degrees()[2] for z,v in zip(proj,picks))
 assert proj[0].gcd(proj[1]).degree()==0
 print('orbit',idx,'saturated finite projections',*[z.degree() for z in proj],'; gcd 1',flush=True)

"""One splitting prime checks all fixed components and the two reduced projective projections."""
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import isqrt
def check_exception(p):
    assert all(p % n for n in range(2,isqrt(p)+1))
    k=fq_default_ctx(p,6,'q'); C=fq_default_poly_ctx(k); X=C.gen(); Z=C.zero(); F=lambda n,field=k:field(int(n)%p)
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
    count=[0,0,0]
    def project(beta,eps,comp,s,P,h,a,u):
        lc=ip([h,a,F(2)],[w1(h)+w0(h)/P(h),w1(a)+w0(a)/P(a),-(4+P(2))/(3*P(2))])
        q=(lc(u)-w1(u))/w0(u)
        J=(X-h)*(X-a)*(X-2)
        Y=[]
        for N in [X*J*(X-u),(X-u)*X**2*(X-2)**2,-w0]:
            I=integ(N)
            D=ip([h,a,F(2),u],[-I(h)/P(h),-I(a)/P(a),-I(F(2))/P(2),-q*I(u)])
            Y.append(exact(I+P*D,J))
        V=(1-X)/((1-beta)/2);pv=rho(1-(1-beta)*X/2)
        E=exact(4*pv-pv(2)*X*(3*X**2-15*X+20),X-2)(V)
        cc=[Z,Z,Z]
        for r in comp:
            j,k=[v for v in comp if v!=r]
            v=C([r**2*(r-eps)**2])
            for n in (j,k):v=v*(n-s*h)*(n-s*a)*(n-2*s)*(n-s*X)
            for k0,z in enumerate([j*k,-j-k,F(1)]):cc[k0]+=v*z
        a0=cc[1]*E[0]-cc[0]*E[1];b0=cc[2]*E[0]-cc[0]*E[2];c0=cc[2]*E[1]-cc[1]*E[2]
        cg=a0*c0-b0*b0
        common=cg
        for t in Y:common=common.gcd(t)
        assert common.degree()==0 and (cg.degree()==4 or max(t.degree() for t in Y)==3),(str(beta),str(eps),str(s))

    for beta,eps in permutations(base,2):
        comp=[r for r in base if r!=beta and r!=eps];rho=-C.one()
        for r in comp:rho*=X-r
        s=beta; P=rho(s*X)/(s**3);hhhh=rms(P-H)
        assert len(hhhh)==2 and hhhh[0]!=hhhh[1] and all(v not in [F(0),F(1),F(2)] for v in hhhh)
        assert all(not P(v).is_zero() for v in [*hhhh,F(2)]) and not w0(F(1)).is_zero()
        project(beta,eps,comp,s,P,*hhhh,F(1))
        r0,r1=rho[0],rho[1];L=rho-X**3;B=r0+r1*X
        for m,case in enumerate([L,L-B-r0,L*beta**2-B*beta*X-r0*X**2]):
            svs=rms(case)
            assert len(svs)==case.degree()==3 and all(s!=v for i,s in enumerate(svs) for v in svs[:i])
            for s in svs:
                assert not s.is_zero() and not rho(s).is_zero()
                P=rho(s*X)/rho(s);u=beta/s
                if m==0:a=-r0/B(s)
                elif m==1:a=-r0/L(s)
                else:a=-r0*s/(beta*L(s))
                assert P(a)==H(a)
                assert a not in [F(0),F(1),F(2),u] and u not in [F(0),F(1),F(2)]
                assert all(not P(z).is_zero() for z in (a,F(2))) and not w0(u).is_zero()
                project(beta,eps,comp,s,P,F(1),a,u)
                count[m]+=1
    assert count==[60,60,60]
    print('first peer at 3: 20 fixed cubic-leading-drop components; first peer at 6/7: 60 + 60 + 60 exceptional sheet checks.')

if __name__=='__main__':
 for i in range(4):check_fixed(i);check_moving(i)
 check_exception(1021)
 print('In the entire remaining chart stage 8 is model, not the second early doubled peer.')
