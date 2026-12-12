from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from collections import Counter
from flint import fq_default_ctx,fq_default_poly_ctx
base=Path(__file__).resolve().parent.parent
cpath=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-both-pairs-twelfth-residue-census'/'replay.py'
assert sha256((cpath.parent/'SHA256SUMS').read_bytes()).hexdigest()=='d13ea8723f8b5a7d73b84f6860994de2b7d65b1ad3ea0eb869f8b0530c3b6883'
assert sha256(cpath.read_bytes()).hexdigest()=='2dc869d3749f0f2d4eec9d159b5b1f5489d69cb575700815136eb52b20247901'
cmod={'__file__':str(cpath)}
with redirect_stdout(StringIO()):
 exec(compile(cpath.read_text().split('\nassert sum(1 for _ in census())==2',1)[0],str(cpath),'exec'),cmod)

def solve(M,b,E):
 n=len(M); A=[row[:]+[q]for row,q in zip(M,b)]
 for i in range(n):
  j=next((j for j in range(i,n)if A[j][i]!=0),None)
  if j is None:return None
  A[i],A[j]=A[j],A[i]
  u=A[i][i];A[i]=[a/u for a in A[i]]
  for j in range(n):
   if i!=j:
    u=A[j][i];A[j]=[a-u*q for a,q in zip(A[j],A[i])]
 return [a[-1]for a in A]

def dot(A,B):return sum(x*y for x,y in zip(A,B))
def lag(R,aa,cc):
 X=R.gen();r=R(0)
 for a,val in zip(aa,cc):
  b=R(val)
  for c in aa:
   if c!=a:b=b*(X-c)/(a-c)
  r+=b
 return r
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
def gam(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+(x*x+x-3)*v)/5]

def geometry(q,E,em,ep,z):
 d=q['d'];R=fq_default_poly_ctx(E);X=R.gen()
 P,m,W0,Wv,j,I3,LL,HH,g=[ep(d[k])for k in ('PP','m','W00','Wv0','j','I3','La','Ha','Vp')]
 pl,yl,xi,t,vy,wy,vx,wx,b0,b1=map(em,(d['S'],d['y'],d['xx'],d['t'],d['vy'],d['wy'],d['v10'],d['w10'],d['b0'],d['b1']))
 va=g(z);W=lambda x,v:P(x)-m(x)*v;WB=lambda x,v:W0(x)+Wv(x)*v
 vbase=[tuple(map(em,a))for a in d['vb']]
 efirst=[tuple(map(em,a))for a in d['ww']]
 tts=[lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w]
 paid=[beta(x,v)for x,v,w in vbase]
 phi=lambda x:132*(t*x)**7/7-330*(t*x)**6/6+300*(t*x)**5/5-120*(t*x)**4/4+20*(t*x)**3/3-(t*x)**2/2
 delta=lambda x:-5*x*j(x)
 co=[[em(c)for c in a]for a in d['co']]
 DH,DC=[[ep(x)for x in d[k]]for k in ('lowH','lowC')]
 dp=lambda x,v,w:[T-dot(co0,beta(x,v))for co0,T in zip(co,(x**5,x*x*v,w))]+[delta(x)]
 pol0=dp(X,E(0),W(X,E(0)));pol1=[t-v for t,v in zip(dp(X,E(1),W(X,E(1))),pol0)]
 hs=ep(d['Hg'])(z)
 assert hs!=0
 vv=vbase+efirst;aat=[E(2),pl,yl];aas=[E(1),xi]
 for i,T in enumerate(tts):
  ft=solve(paid,[T(x,v,w)for x,v,w in vbase],E);assert ft is not None
  It=lambda x,v:dot(ft,gam(x,v));dt=lambda x,v,w:T(x,v,w)-dot(ft,beta(x,v))
  st=lambda x:x**7/7 if i==0 else 0*x
  ydt=dt(yl,vy,wy)
  r0=[It(x,v)-st(x)for x,v,w in vbase]
  r0.extend(It(x,v)-st(x)+(w-WB(x,v))*ydt/delta(yl)for x,v,w in efirst[:2])
  r0.append(It(xi,vx)-st(xi)+dot((b0,b1),[dt(*a)for a in efirst[:2]]))
  sl=[];ic=[]
  for a,b in ((1,2),(3,4),(5,6)):
   x,v,w=vv[a];y,vb,wb=vv[b];assert x==y
   u=(r0[b]-r0[a])/(vb-v);sl.append(u);ic.append((r0[a]-u*v)/P(x))
  p0=lag(R,aat,sl);q0=lag(R,aat,ic)
  p0+=I3*lag(R,aas,[(r0[r]-v*p0(x)-P(x)*q0(x))/(I3(x)*v)for r in (0,7)for x,v,w in (vv[r],)])
  sc=ep(d['data'][i][0])(z)/hs
  DH.append(It(X,E(1))-It(X,E(0))-p0+sc*I3*LL)
  DC.append(It(X,E(0))-st(X)-P*q0-sc*I3*HH)
  b=dt(X,E(0),W(X,E(0)));pol0.append(b);pol1.append(dt(X,E(1),W(X,E(1)))-b)
 def db(x,v):return [b(x)+v*a(x)for a,b in zip(pol1,pol0)]
 def dbjet(x,v,w):return [b.derivative()(x)+v*a.derivative()(x)+w*a(x)for a,b in zip(pol1,pol0)]
 Q=ep(d['Q'])(z);assert Q!=0
 k,u,l=[ep(x)(z)/Q for x in d['Qs']]
 Rt=ep(d['R0'])+k*ep(d['R1'])+u*ep(d['Ru'])+l*j
 qt=-3*k*X/2+u*(X-2)
 sqA=Rt-qt*m;sqB=qt*P
 assert va*va-sqA(z)*va-sqB(z)==0
 return dict(R=R,X=X,P=P,m=m,phi=phi,t=t,vv=vv,ln=[DH,DC],db=db,dbjet=dbjet,pl=pl,yl=yl,xi=xi,va=va,vx=vx,sqA=sqA,sqB=sqB,g=g)

def finite(q):
 B=q['F'];Bpoly=q['R']
 def factors(f):return [p for p,m in f.factor()[1]]
 for state,g0 in [('diag',q['gd']),('mob',q['gm'])]:
  for g in factors(g0):
   E=fq_default_ctx(29,2*g.degree(),var='r');R=fq_default_poly_ctx(E)
   bas=R([E(int(c))for c in B.modulus().coeffs()])
   # A single embedding suffices; all roots over it are checked explicitly.
   erb=bas.roots();assert len(erb)==2 and all(m==1 for _,m in erb)
   eu=erb[0][0]
   em=lambda a:sum((E(int(c))*eu**i for i,c in enumerate((a if hasattr(a,'polynomial') else B(a)).polynomial().coeffs())),E(0))
   ep=lambda p:R([em(c)for c in p.coeffs()])
   roots=ep(g).roots();assert len(roots)==g.degree() and all(m==1 for _,m in roots)
   for z,m in roots:
    yield state,g.degree(),E,R,em,ep,z

def eval_biv(b,z,x,ep):
 return sum(ep(c)(z)*x**i for i,c in enumerate(b.c))

results=Counter()
with redirect_stdout(StringIO()):
 pres=list(cmod['census']())
assert len(pres)==2
for pre in pres:
 for state,degree,E,R,em,ep,z in finite(pre):
  G=geometry(pre,E,em,ep,z);X=G['X'];g=G['g'];va=G['va'];A=G['sqA'];U=G['sqB'];xi=G['xi'];S=G['pl'];y=G['yl']
  w=z if state=='diag' else -ep(pre['ll0'])(z)/ep(pre['ll1'])(z)
  As=[eval_biv(a,z,w,ep)for a in pre['A']];Bs=[eval_biv(a,z,w,ep)for a in pre['B']]
  ba=[E(1),E(2),S,y,xi,z]
  idx=next((i for i,a in enumerate(As)if a!=0),None)
  args=[]
  if state=='mob':
   assert idx is not None and w not in ba
   v1=g(w)-(w-1)*(w-xi)*(w-z)*Bs[idx]/As[idx]
   assert v1*v1-A(w)*v1-U(w)==0
   args.append(('mob',G['db'](w,v1),v1))
  else:
   sa=2*va-A(z);vb=A(z)-va
   assert sa!=0
   slope=(A.derivative()(z)*va+U.derivative()(z))/sa
   args.append(('coincident-new',G['dbjet'](z,va,slope),va))
   assert (idx is None)==(degree==3)
   if idx is None:
    assert vb!=va and vb*vb-A(z)*vb-U(z)==0
    args.append(('different-head',G['db'](z,vb),vb))
  base=[G['db'](y,E(0)),G['db'](y,E(1)),G['db'](xi,G['vx']),G['db'](z,va)]
  DH,DC=G['ln']
  for kind,d5,vw in args:
   D=base+[d5];Ds=list(map(list,zip(*D)))
   for active in combinations(range(7),5):
    mat=[[c[i]for i in active]for c in D]
    if solve(mat,[E(1)]*5,E)is not None:break
   else:
    raise AssertionError('thirteenth five-donor rank')
   lift=[]
   for i in range(7):
    if i in active:continue
    sol=solve(mat,Ds[i],E);assert sol is not None
    lift.append((DH[i]-dot(sol,[DH[j]for j in active]),DC[i]-dot(sol,[DC[j]for j in active])))
   ah,ch=lift[0];aj,cj=lift[1]
   Phi=G['phi'](X)*(X-1/G['t'])
   basisP=[X**i for i in range(6)]
   basisC=[G['P']*X**i for i in range(4)]+[Phi]
   fg=lambda x,v:[v*p(x)for p in basisP]+[p(x)for p in basisC]
   nodes=[fg(x,v)for x,v,w0 in G['vv']]+[fg(z,va)]
   if kind=='coincident-new':
    nodes.append([slope*p(z)+va*p.derivative()(z)for p in basisP]+[p.derivative()(z)for p in basisC])
   else:nodes.append(fg(w,vw))
   assert len(nodes)==10
   for i in range(11):
    ids=[j for j in range(11)if i!=j]
    sol=solve([[r[j]for j in ids]for r in nodes],[-r[i]for r in nodes],E)
    if sol is not None:
     cc8=[E(0)]*11;cc8[i]=E(1)
     for l,u0 in zip(ids,sol):cc8[l]=u0
     break
   else:
    raise AssertionError('early grade-eight band rank')
   a8=dot(cc8[:6],basisP);c8=dot(cc8[6:],basisC)
   p13=ah*cj-aj*ch
   old=(X-2)**2*(X-S)**2*(X-y)**2*(X-1)*(X-xi)*(X-z)*(X-w)
   p13,rr=divmod(p13,old)
   assert rr==0 and p13.degree()<=1
   S0=ch*ch+ch*ah*A-ah*ah*U;S1=cj*cj+cj*aj*A-aj*aj*U
   s0,r0=divmod(S0,old);s1,r1=divmod(S1,old)
   assert r0==r1==0 and s0.degree()<=4 and s1.degree()<=4

   p8,r8=divmod(ah*c8-a8*ch,old);p81,r81=divmod(aj*c8-a8*cj,old)
   if kind=='coincident-new' and degree==3:
    assert r8!=0 and r81!=0 and r8.degree()==r81.degree()==9
    results[(str(pre['xi']),'early coalescent cubic',degree)]+=1
    continue
   assert r8==r81==0 and max(p8.degree(),p81.degree())<=2
   assert max(s0.degree(),s1.degree())==4
   assert s0.gcd(s1).gcd(p8).gcd(p81).degree()==0
   if kind=='different-head':
    assert p8(z)!=0 and p81(z)!=0
    old_single=[E(1),xi]
   else:
    old_single=[E(1),xi,z,w]
   for x in old_single:assert ah(x)!=0 or aj(x)!=0 or a8(x)!=0
   results[(str(pre['xi']),kind,degree)]+=1
for tenth in ('9*u + 24','20*u + 11'):
 counts={k:v for (t,k,d),v in results.items()if t==tenth and d==3}
 assert counts=={'early coalescent cubic':3,'different-head':3}
 assert [(n,results[tenth,'coincident-new',n])for n in (2,7)]==[(2,2),(7,7)]
 assert [(n,results[tenth,'mob',n])for n in (1,2)]==[(1,4),(2,2)]
 print(f'tenth {tenth}: all 3 coalescent cubic residues violate the exact mixed-polynomial earlier factors')
 print('all 9 other coalescent, 6 distinct-residue and 3 different-head candidates: unit quartic, coprime mixed gate, and no lifted old thirteenth')
assert sum(results.values())==42
print('complete F138 silent both-pairs exclusion; actual equal twelfth and equal residue but different clocks both covered')
