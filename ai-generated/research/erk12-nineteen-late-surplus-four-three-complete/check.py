"""Exact primary elimination, projective ninth-row obstructions, and exceptional sheets."""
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
 dc=mul((y-1)*(y-2)**2,p2)
 wi0,wr=quoX(mul(d,dl,w0)+mul(dl*w1-el,pp),J);rems=[wr]
 Ds=[];CN=[];IN=[]
 for N in [X**2*(X-2)**2,X**3*(X-2)**2,-w0]:
  I=integ(N);ia=ev(div(I,X**2),y)
  c=-mul((y-2)**2,p2,ev(I,cc(1)),(X-y)*(X-2))+mul(p2,ia,(X-1)*(X-2))+mul((y-1)*(y-2),d,ev(I,cc(2)),(X-1)*(X-y))
  dn,rm=quoX(mul(d,dc,I)+mul(pp,c),J);rems.append(rm);IN.append(I);Ds.append(dn);CN.append(c)
 IB=[roll(z,6) for z in IN];JU=mul(beta-S,beta-S*y,beta-2*S)
 CR=[mul(S,pp,roll(c,2))-mul(JU,z) for c,z in zip(CN,Ds)]
 HB=mul(IB[2],CR[1]-X*CR[0])-mul(IB[1]-X*IB[0],CR[2])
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
 WI=divmon(trans(wi0,wi0.degrees()[3]),mul(L,L,L),2)
 CG=divmon(trans(CG,CG.degrees()[3]),mul(d,d),2)
 def resquad(ff,gg,n,sp,op,one,zero):
  ff=sp(ff);gg=sp(gg);ff=ff+[zero]*(3-len(ff));gg=gg+[zero]*(n+1-len(gg));c,b,a=ff
  def pp(*args):return reduce(op,args,one)
  hp=[2*one,-b];aps=[one];cps=[one]
  for i in range(n):aps.append(op(a,aps[-1]));cps.append(op(c,cps[-1]))
  for i in range(2,n+1):hp.append(-op(b,hp[-1])-pp(a,c,hp[-2]))
  v=zero
  for i,gi in enumerate(gg):
   v+=pp(gi,gi,cps[i],aps[n-i])
   for j in range(i+1,n+1):v+=pp(gi,gg[j],cps[i],aps[n-j],hp[j-i])
  return v
 assert WI.degrees()[4]==2 and CG.degrees()[4]<=4
 z=resquad(WI,CG,4,lambda f:split(f,4),prod,one,cc(0))
 a,b=split(z,3)
 zn=mul(a,a)+mul(B,a,b)-mul(bterm,b,b)
 guards=[S,S-beta,2*S-beta,d,p2,roll(w0,5),L,L-B-r0,mul(L,beta,beta)-mul(B,beta,S)-mul(r0,S,S)]
 cand=norm_saturation(zn,guards)
 assert zn.degrees()[2]==128 and cand.degrees()[2]==32,(zn.degrees(),cand.degrees())
 # The following are raw secondary projections. No unproved scalar contents
 # are divided out, even in the good reduction.
 H=trans(HB,HB.degrees()[3]);n=max(z.degrees()[3] for z in Ds)
 Ds=[trans(v,n) for v in Ds]
 from flint import nmod_mpoly_ctx
 prime=1021;F=nmod_mpoly_ctx.get(('S','T','y'),prime);ss,tt,yy=F.gens()
 ts=[z for z in range(prime) if (33*z**4-30*z*z+5)%prime==0]
 tv=ts[0];uv=next(z for z in ts if (11*(tv**2+z**2)-10)%prime==0)
 def ff(f):
  D={}
  for (i,j,k,l,m),v in f.terms():
   w=int(v.numerator)*pow(int(v.denominator),-1,prime)*pow(uv,i,prime)*pow(tv,j,prime)
   D[k,l,m]=(D.get((k,l,m),0)+w)%prime
  return F.from_dict(D)
 def fs(f,j):
  return [F.from_dict({tuple(0 if k==j else d for k,d in enumerate(e)):v for e,v in f.terms() if e[j]==i}) for i in range(f.degrees()[j]+1)]
 b0=ff(B);l0=ff(bterm);zero=F.constant(0);unit=F.constant(1)
 def mprod(f,g):
  f=fs(f,1)+[zero]*2;g=fs(g,1)+[zero]*2;k=f[1]*g[1]
  return f[0]*g[0]+k*l0+tt*(f[0]*g[1]+f[1]*g[0]+b0*k)
 def nn(f):
  a,b=(fs(f,1)+[zero]*2)[:2];return a*a+b0*a*b-l0*b*b
 A=ff(pp); ca=fs(A,2); ys=[]
 for z in map(ff,Ds):
  cs=fs(z,2)+[zero]*4
  ys.append([sum((yy**(k-j-1)*(mprod(A,cs[k])-mprod(z,ca[k])) for k in range(j+1,4)),zero) for j in range(3)])
 f=ys[2];g=[a-yy*b for a,b in zip(ys[1],ys[0])]
 t0=mprod(f[1],g[0])-mprod(f[0],g[1]);t1=mprod(f[2],g[0])-mprod(f[0],g[2]);t2=mprod(f[2],g[1])-mprod(f[1],g[2])
 HM=mprod(t0,t2)-mprod(t1,t1)
 residual=ff(cand)
 assert residual.degrees()[0]==32
 for gate,cap in [(ff(H),4),(HM,10)]:
  assert gate.degrees()[2]<=cap
  zp=resquad(ff(WI),gate,cap,lambda f:fs(f,2),mprod,unit,zero)
  assert residual.gcd(nn(zp)).degrees()[0]==0
 print('orbit',idx,': degree-128 eighth condition -> degree-32 residual; both raw ninth alternatives have coprime projections.',flush=True)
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
 L4=mul(L,L,L,L);dpre=mul(j2,L4);dc=mul(p2,j2,dpre)
 WI=divmon(mul(d,pi,w0)+mul(pi*w1-LL,P),J,4); WI=divmon(ev(WI,y),S**6*(S-2),2)
 Ilist=[];C0=[];D=[]
 for N in [X**2*(X-2)**2,X**3*(X-2)**2,-w0]:
  I=integ(N);I2=ev(I,cc(2));ip=mul(div(I,X**2),div(j2-J2,X-2))
  for k in (5,4,3,2):
   lco=split(ip,4)[-1] if ip.degrees()[4]==k else cc(0)
   ip=mul(L,ip)-mul(lco,X**(k-2),J2)
  c0=mul(p2,j2,ip)+mul(J2,-mul(d,dpre,I2)-mul(p2,ev(ip,cc(2))))
  dn=divmon(mul(d,dc,I)+mul(P,c0),J,4)
  Ilist.append(I);C0.append(c0);D.append(dn)
 Y=[div(mul(ev(P,y),v)-mul(P,ev(v,y)),X-y) for v in D]
 CR=[mul(ev(P,y),ev(c,cc(1)))-mul(ev(J,cc(1)),ev(v,y)) for c,v in zip(C0,D)]
 ib=[ev(v,cc(1)) for v in Ilist]
 beta9=mul(ib[2],CR[1]-y*CR[0])-mul(ib[1]-y*ib[0],CR[2])
 LC=[cc(0)]*3
 for r in roots:
  j,k=[z for z in roots if z!=r]
  val=mul(r,r,r-eps,r-eps,mul(r,si)-S)
  for z in (j,k):
   val=mul(val,ev(H,mul(z,si)),z-2*s,z-s*y)
  for level,c in enumerate([mul(j,k),-j-k,one]):LC[level]+=mul(val,c)
 t0=(1-beta)/2; pv=-mul(*(1-t0*X-z for z in roots))
 EE=div(4*pv-mul(ev(pv,cc(2)),X*(3*X**2-15*X+20)),X-2)
 E=split(ev(EE,mul(1-X,kinv(t0))),4);E+=[cc(0)]*(3-len(E))
 l0=mul(LC[1],E[0])-mul(LC[0],E[1]);l1=mul(LC[2],E[0])-mul(LC[0],E[2]);l2=mul(LC[2],E[1])-mul(LC[1],E[2])
 CG=mul(l0,l2)-mul(l1,l1)

 assert (WI.degrees()[2],WI.degrees()[3],CG.degrees()[2],CG.degrees()[3])==(1,2,2,4)
 e0=divmon(syldet(WI,CG,3,2,4),mul(d,d),2)
 assert e0.degrees()[2]==2
 from flint import nmod_mpoly_ctx
 pp=1021;C2=nmod_mpoly_ctx.get(('S','y','X'),pp);ss,yy,xx=C2.gens()
 ts=[z for z in range(pp) if (33*z**4-30*z*z+5)%pp==0]
 tt=ts[0];uu=next(z for z in ts if (11*(tt**2+z**2)-10)%pp==0)
 def finite(f):
  dic={}
  for (i,j,k,l,m),v in f.terms():
   w=int(v.numerator)*pow(int(v.denominator),-1,pp)*pow(uu,i,pp)*pow(tt,j,pp)
   dic[k,l,m]=(dic.get((k,l,m),0)+w)%pp
  return C2.from_dict(dic)
 # Raw gates have no normalization that could divide through a possible remaining root.
 F=finite(Y[2]);G=finite(Y[1]-y*Y[0]);W=finite(WI);cand=finite(e0)
 assert F.degrees()[2]==2 and G.degrees()[2]==2 and W.degrees()[1]==2 and cand.degrees()[0]==2
 x9=F.resultant(G,2)
 # Ordinary resultants here equal their nominal homogenizations up to powers
 # of W's leading y-coefficient or F's leading X-coefficient if a cap drops.
 # Both inner arguments have full X-degree; explicitly account for outer caps.
 def projected(f,cap):
  m=f.degrees()[1];assert 0<=m<=cap
  leading=C2.from_dict({(k,0,j):v for (k,i,j),v in W.terms() if i==2})
  return W.resultant(f,1)*leading**(cap-m)
 B9=projected(finite(beta9),4);M9=projected(x9,10)
 assert cand.gcd(B9).degrees()[0]==0 and cand.gcd(M9).degrees()[0]==0
 print('orbit',idx,': degree-2 residual; both original ninth-row alternatives have coprime projections.')
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from math import isqrt
def check_final_exception(p):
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
        J=(X-h)*(X-a)*(X-2);wi=exact(w0+(w1-lc)*P,J)
        V=(1-X)/((1-beta)/2);pv=rho(1-(1-beta)*X/2)
        E=exact(4*pv-pv(2)*X*(3*X**2-15*X+20),X-2)(V)
        cc=[Z,Z,Z]
        for r in comp:
            j,k=[v for v in comp if v!=r]
            v=C([r**2*(r-eps)**2])
            for z in (j,k):v=v*(z-s*h)*(z-s*a)*(z-2*s)*(z-s*X)
            for i,c in enumerate([j*k,-j-k,F(1)]):cc[i]+=v*c
        b=cc[1]*E[0]-cc[0]*E[1];c=cc[2]*E[0]-cc[0]*E[2];dd=cc[2]*E[1]-cc[1]*E[2];g=b*dd-c*c
        assert wi.gcd(g).degree()==0 and (wi.degree()==2 or g.degree()==4),(str(beta),str(eps),str(s),str(a),str(u))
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
 for i in range(4):
  check_fixed(i)
  check_moving(i)
 check_final_exception(1021)
 print('The aligned late-surplus full-spread one-clock-escape (4,3) chart is empty.')
