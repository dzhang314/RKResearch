#!/usr/bin/env python3
"""Finite-step full/weighted absolute tree envelopes on a frozen benign polynomial panel."""
import argparse,hashlib,sys
from pathlib import Path
p0=argparse.ArgumentParser(add_help=False);p0.add_argument('--repo',required=True,type=Path);a0,_=p0.parse_known_args()
P0=a0.repo/'erk-accuracy-linear-relative-envelope'/'replay.py'
assert hashlib.sha256(P0.read_bytes()).hexdigest()=='a0762549b92ccf7471ef46f82a5991ce29d6e339755e2a421a6938e41cfa7803'
s=P0.read_text();mark='E={};cacheR={};now=time.monotonic()';assert s.count(mark)==1
exec(compile(s.split(mark)[0],str(P0),'exec'),globals())
from conditioning import Domain
from core import trees,fac,sym
B=R/'erk-accuracy-memory-electrodiffusion-holdout'
PIN={'catalog.json':'873722c90afa4b1dad4a6dddb56bfae1f6c003485ec3414aa432b2a687729f18',
 'local-observations.json.gz':'d8175cc6ddcbfdf681670d021557f3fc0c03cf1b21cdd0922fd95a4191c8f581',
 'methods.json':'55438505fd3d2472cead9a3beff56344318d48ca6911ac49f15a7a132efd9829',
 'references.json.gz':'2426d12289926501dbfe4cdfba256c2161933aae7102b8abcac48b58742bbfc2'}
for x,h in PIN.items():assert hashlib.sha256((B/x).read_bytes()).hexdigest()==h
def read(x):return json.load(gzip.open(B/x,'rt'))if x.endswith('.gz')else json.load(open(B/x))
MODELS={x['id']:x for x in read('catalog.json')};REF={x['id']:x for x in read('references.json.gz')}
OBS={x['id']:x['observations']for x in read('local-observations.json.gz')}
MS={x['id']:x for x in read('methods.json')if 4<=x['order']<=8};assert len(MS)==40
alias={'Classical RK4':'RK4','Three-eighths RK4':'3/8'}
if args.pilot:MS={k:MS[k]for k in ('Classical RK4','Three-eighths RK4','Butcher 5','Fehlberg 8','Verner 8','CV8')}
N=12;M=64;ctx.prec=448
@cache
def shape(t):
 k=len(t)
 if k>3:return None
 counts=[0]*4;counts[k]=1
 for u in t:
  v=shape(u)
  if v is None:return None
  for j,x in enumerate(v):counts[j]+=x
 return tuple(counts)
TS={n:trees(n)for n in range(1,N+1)}
EXACT={}
for n,ts in TS.items():
 assert sum(Q(1,fac(t)*sym(t))for t in ts)==Q(1,n)
 D=collections.defaultdict(lambda:Q(0))
 for t in ts:
  q=shape(t)
  if q is not None:
   assert sum(q)==n and sum(j*v for j,v in enumerate(q))==n-1
   D[q]+=Q(1,fac(t)*sym(t))
 EXACT[n]=dict(D)
def magn(x):
 a,b=bnd(x);return interval(Q(0)if a<=0<=b else min(abs(a),abs(b)),max(abs(a),abs(b)))
def mass_table(z):
 dom=Domain(z);A,b=dom.numbers(z['table']);A=tuple(tuple(cv(v)for v in row)for row in A);b=tuple(map(cv,b));n0=len(b)
 UA=tuple(tuple(magn(v)for v in row)for row in A);ub=tuple(map(magn,b));one=(arb(1),)*n0;zero=arb(0)
 R0=tuple(tuple((j,v)for j,v in enumerate(row)if not v.is_zero())for row in A)
 RA=tuple(tuple((j,v)for j,v in enumerate(row)if not v.is_zero())for row in UA)
 def dot(row,x):return sum((v*x[j]for j,v in row),arb(0))
 def phi(t):
  if not t:return one,one
  d=[av(u)for u in t]
  return (tuple(math.prod(x[0][i]for x in d)for i in range(n0)),tuple(math.prod(x[1][i]for x in d)for i in range(n0)))
 @cache
 def av(t):
  x,y=phi(t);return tuple(dot(row,x)for row in R0),tuple(dot(row,y)for row in RA)
 F={};U={};G={};V={};SF={};KF={};SG={};KG={};p=z['order']
 for n,ts in TS.items():
  a0=arb(0);a1=arb(0);g={};u={};sf=[arb(0)]*n0;kf=[arb(0)]*n0;sg={};kg={}
  for t in ts:
   x,y=phi(t);w=sum((v*a for v,a in zip(x,b)),arb(0))-cv(Q(1,fac(t)))
   if n<=p:
    assert w.contains(0);w=arb(0)
   else:w=magn(w)/sym(t)
   w1=sum((v*a for v,a in zip(y,ub)),arb(0))/sym(t)
   a0+=w;a1+=w1;q=shape(t)
   avs=av(t)[0];sigma=sym(t)
   si=tuple(abs(v)/sigma for v in avs);ki=tuple(abs(v)/sigma for v in x)
   sf=[a+v for a,v in zip(sf,si)];kf=[a+v for a,v in zip(kf,ki)]
   if q is not None:
    g[q]=g.get(q,arb(0))+w;u[q]=u.get(q,arb(0))+w1
    sg[q]=[a+v for a,v in zip(sg.get(q,[arb(0)]*n0),si)]
    kg[q]=[a+v for a,v in zip(kg.get(q,[arb(0)]*n0),ki)]
  F[n]=a0;U[n]=a1;G[n]=g;V[n]=u;SF[n]=sf;KF[n]=kf;SG[n]=sg;KG[n]=kg
 av.cache_clear();Domain.value.cache_clear()
 return {'F':F,'U':U,'G':G,'V':V,'absA':UA,'absb':ub,'SF':SF,'KF':KF,'SG':SG,'KG':KG}
TAB={};now=time.monotonic()
for k,z in MS.items():
 q=T[alias.get(k,k)];assert q['order']==z['order'];t=mass_table(q);p=z['order']
 assert abs(float(t['F'][p+1].mid())/z['conventionalNorms']['L1']-1)<1e-10,(k,float(t['F'][p+1].mid()),z['conventionalNorms'])
 TAB[k]=t
 print('tree masses',k,p,len(TS[N]),'seconds',round(time.monotonic()-now,2),flush=True)
def derivative_profile(m,y):
 n=m['dimension'];clock=any(n in mon for row in m['monomials']for c,mon in row)
 x=tuple(map(Q,y))+((Q(0),)if clock else());assert len(x)==n+clock
 rows=list(m['monomials'])+([ [('1',[])] ]if clock else[])
 d=len(rows);D=[collections.defaultdict(lambda:[Q(0)]*d)for i in range(4)]
 for i,row in enumerate(rows):
  for c,mon in row:
   c=Q(c);mon=tuple(mon);a=collections.Counter(mon);assert len(mon)<=3
   for k in range(len(mon)+1):
    for v in {tuple(sorted(u))for u in itertools.combinations(mon,k)}:
     b=collections.Counter(v)
     # Multiset falling factorial, not k! for distinct indices.
     z=c
     for j,m0 in a.items():z*=math.prod(range(m0-b[j]+1,m0+1))*x[j]**(m0-b[j])
     D[k][v][i]+=z
 m0=[max((sum(map(abs,v))for v in d.values()),default=Q(0))for d in D];F=m0[0];assert F>0
 L=min(lo(cv(F/m0[k]).root(k))for k in range(1,4)if m0[k])
 assert L>0 and all(m0[k]*L**k<=F for k in range(1,4))
 q=tuple(m0[k]*L**k/F for k in range(4));assert q[0]==1 and all(0<=t<=1 for t in q)
 return F,L,q,m0,clock
def product(q,v):return math.prod(a**k for a,k in zip(q,v))
def weighted(g,q):
 return sum((x*cv(product(q,t))for t,x in g.items()),arb(0))
def flow_series(q):
 # Exact coefficient balls from an independently recurred positive
 # scalar polynomial ODE; true tails dominated by 1/n.
 q=tuple(map(cv,q));x=[arb(0)];x2=[];x3=[]
 for k in range(M):
  x2.append(sum((x[j]*x[k-j]for j in range(k+1)),arb(0)))
  x3.append(sum((x2[j]*x[k-j]for j in range(k+1)),arb(0)))
  x.append(((1 if k==0 else 0)+q[1]*x[k]+q[2]*x2[k]/2+q[3]*x3[k]/6)/(k+1))
 return x
def upper_flow_tail(r,coeff=None):
 if coeff is None:return hi(-cv(1-r).log()-sum((cv(r**n/Q(n))for n in range(1,N+1)),arb(0)))
 return hi(sum((x*cv(r**n)for n,x in enumerate(coeff)if n>N),arb(0)))+r**(M+1)/(Q(M+1)*(1-r))
def U_eval(t,r,q):
 # Exact scalar unsigned tableau majorant. Numerical guard only:
 # too vast for a useful certificate is not a failure of the theorem.
 A,b=t['absA'],t['absb'];K=[]
 def g(x):
  if q is None:
   if x.upper()>200:return None
   return x.exp()
  return 1+x*(cv(q[1])+x*(cv(q[2])/2+x*cv(q[3])/6))
 for row in A:
  X=cv(r)*sum((a*v for a,v in zip(row,K)),arb(0));v=g(X)
  if v is None or not v.is_finite()or v.upper()>arb(2)**300:return None
  K.append(v)
 return cv(r)*sum((a*v for a,v in zip(b,K)),arb(0))
def partial(t,r,q):
 if q is None:D=t['F'];U=t['U']
 else:
  D={n:weighted(t['G'][n],q)for n in TS};U={n:weighted(t['V'][n],q)for n in TS}
 z=sum((D[n]*cv(r**n)for n in TS),arb(0));u=sum((U[n]*cv(r**n)for n in TS),arb(0))
 return D,z,u
def stage_tail(t,r,q):
 # Signed coefficient before absolute gives exact stage masses.
 # K_i=g_q(S_i); recursively bound only the omitted coefficients.
 d=len(t['absb']);s=[arb(0)]*d;k=[arb(0)]*d
 for n in TS:
  g=arb(1)
  if q is None:S,K=t['SF'][n],t['KF'][n]
  else:
   S=[arb(0)]*d;K=[arb(0)]*d
   for a,v in t['SG'][n].items():
    u=cv(product(q,a));S=[x+u*y for x,y in zip(S,v)]
   for a,v in t['KG'][n].items():
    u=cv(product(q,a));K=[x+u*y for x,y in zip(K,v)]
  s=[x+cv(r**n)*y for x,y in zip(s,S)];k=[x+cv(r**(n-1))*y for x,y in zip(k,K)]
 tails=[]
 for i,row in enumerate(t['absA']):
  X=hi(s[i])+r*sum((hi(a)*v for a,v in zip(row,tails)),Q(0))
  assert X>=0
  if q is None:
   if X>200:return None
   U=cv(X).exp()
  else:U=1+cv(X)*(cv(q[1])+cv(X)*(cv(q[2])/2+cv(X)*cv(q[3])/6))
  if not U.is_finite()or U.upper()>arb(2)**300:return None
  v=hi(U)-lo(k[i]);assert v>=0
  tails.append(v)
 return r*sum((hi(a)*v for a,v in zip(t['absb'],tails)),Q(0))
def cert(t,r,q,flowTail):
 D,z,u=partial(t,r,q);l,h=bnd(z);assert l>0
 U=U_eval(t,r,q)
 old=None
 if U is not None:
  tail=hi(U-u);assert tail>=0;old=(l,h+tail+flowTail)
 improved=stage_tail(t,r,q)
 if improved is None:return D,z,old,old
 new=(l,h+improved+flowTail)
 if old is not None:new=(l,min(new[1],old[1]))
 return D,z,old,new
def fmid(x):return float(x.mid())
profiles={};records=[];checks=collections.Counter()
for mid,m in MODELS.items():
 n=m['dimension'];refs={(x['state'],x['div']):x for x in REF[mid]['local']}
 for i,y in enumerate(m['states']):
  F,L,q,der,clock=derivative_profile(m,y);V=flow_series(q)
  for k in TS:
   exact=sum(a*product(q,v)for v,a in EXACT[k].items())
   assert lo(V[k])<=exact<=hi(V[k]);checks['scalarTreeCoefficientChecks']+=1
  for div in (1,2,4):
   h=Q(m['h'])/div;r=h*F/L;key=(mid,i,div)
   info={'F':str(F),'L':str(L),'r':str(r),'normalizedDerivatives':list(map(str,q)),
         'm':list(map(str,der)),'clockAugmented':clock}
   profiles[json.dumps(key)]=info
   if r>=1:
    checks['outsideRadiusDesigns']+=1;info['eligible']=False;continue
   info['eligible']=True;checks['eligibleDesigns']+=1
   Dminus=-(cv(r-1)+2*(-cv(r)).exp()).log()
   Dplus=-cv(1-r).log();assert lo(Dminus)>0
   ref=refs[i,div];rad=Q(ref['certificate']['radiusUpper']);y0=tuple(map(Q,y));v=tuple(Q(x)-u for x,u in zip(ref['endpoint'],y0))
   a=sum(max(Q(0),abs(x)-rad)for x in v)+(h if clock else 0);b=sum(abs(x)+rad for x in v)+(h if clock else 0)
   assert b>=L*lo(Dminus)and a<=L*hi(Dplus)
   checks['chordIntervalChecks']+=1;checks['chordIntervalStrictlyInside']+=int(a>=L*hi(Dminus)and b<=L*lo(Dplus))
   info['exactDisplacementBounds']=pair(a,b);info['chordLower']=str(L*lo(Dminus));info['chordUpper']=str(L*hi(Dplus))
   tf=upper_flow_tail(r);tp=upper_flow_tail(r,V);assert tf>=0 and tp>=0
   for x in OBS[mid]:
    k=x['method']
    if k not in MS or x['state']!=i or x['div']!=div:continue
    t=TAB[k];z=MS[k];p=z['order'];full,fp,FB,F2=cert(t,r,None,tf);weightedD,wp,WB,W2=cert(t,r,q,tp)
    row={'id':mid,'domain':m['domain'],'state':i,'div':div,'method':k,'order':p,'family':z['family'],
         'rho':float(r),'actualRMS':x['truncation'],'pred':{
          'convL1':z['conventionalNorms']['L1'],'relativeMax':z['relativeNorms']['Linf'],
          'fullPartial':float(fp.mid()),'profilePrincipal':float(weightedD[p+1].mid()),
          'profilePartial':float(wp.mid()),'signedPrincipal':x['principal'],'signedTwoGrade':x['twoGrade']},
         'fullBounds':pair(*FB)if FB else None,'profileBounds':pair(*WB)if WB else None,
         'fullStageTailBounds':pair(*F2)if F2 else None,'profileStageTailBounds':pair(*W2)if W2 else None}
    checks['eligibleObservations']+=1
    # Compare conservative archived numerical proxy (not a new
    # independently rigorous measured endpoint) to rigorous envelope.
    proxy=math.sqrt(n)*(x['truncation']*(1+1e-13)+x['truthRadius']+x['exactStepDifferenceBound'])
    if FB:
     checks['fullTailFinite']+=1;checks['fullWithinFactor2']+=FB[1]<=2*FB[0];checks['fullWithinFactor1p1']+=FB[1]<=Q(11,10)*FB[0]
     checks['fullProxyCheck']+=1;assert proxy<=float(L*FB[1])*(1+1e-12)
     row['fullUpperOverLower']=float(FB[1]/FB[0]);row['euclideanProxyOverFullUpper']=proxy/float(L*FB[1])
    if WB:
     checks['profileTailFinite']+=1;checks['profileWithinFactor2']+=WB[1]<=2*WB[0];checks['profileWithinFactor1p1']+=WB[1]<=Q(11,10)*WB[0]
     checks['profileProxyCheck']+=1;assert proxy<=float(L*WB[1])*(1+1e-12),(mid,k,i,div,proxy,float(L*WB[1]))
     row['profileUpperOverLower']=float(WB[1]/WB[0]);row['euclideanProxyOverProfileUpper']=proxy/float(L*WB[1])
    for name,new,old in (('full',F2,FB),('profile',W2,WB)):
     if new:
      checks[name+'StageTailFinite']+=1;checks[name+'StageTailWithinFactor2']+=new[1]<=2*new[0]
      checks[name+'StageTailWithinFactor1p1']+=new[1]<=Q(11,10)*new[0]
      assert proxy<=float(L*new[1])*(1+1e-12)
      row[name+'StageTailUpperOverLower']=float(new[1]/new[0])
      row['euclideanProxyOver'+name.title()+'StageTailUpper']=proxy/float(L*new[1])
      if old:
       assert new[1]<=old[1];row[name+'StageTailImprovement']=float(old[1]/new[1])
    records.append(row)
 print('model',mid,'eligible accumulated',len(records),'seconds',round(time.monotonic()-now,2),flush=True)
def quant(x):
 z=sorted(x)
 if not z:return None
 return [z[0],z[int(.1*(len(z)-1))],statistics.median(z),z[int(.9*(len(z)-1))],z[-1]]
def skills(rows,names):
 D=collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(list)))
 for x in rows:D[x['domain']][x['id']][(x['state'],x['div'],x['order'])].append(x)
 B={}
 for dom,m in D.items():
  A={}
  for mid,z in m.items():
   blocks=[]
   for k,xx in z.items():
    v=[(a,b)for a,b in itertools.combinations(xx,2)if a['family']!=b['family']and a['actualRMS']!=b['actualRMS']and
       all(a['pred'][j]is not None and b['pred'][j]is not None and a['pred'][j]>0 and b['pred'][j]>0 for j in names)]
    if v:blocks.append(v)
   if blocks:A[mid]=blocks
  if A:B[dom]=A
 out={}
 for k in names:
  d=s=c=0.;Npair=0
  for dom,m in B.items():
   for mid,blocks in m.items():
    for v in blocks:
     w=1/(len(B)*len(m)*len(blocks)*len(v))
     for a,b in v:
      r=math.log(a['actualRMS']/b['actualRMS']);z=math.log(a['pred'][k]/b['pred'][k]);d+=w*r*r;s+=w*(r-z)**2;c+=w*(1 if r*z>0 else .5 if z==0 else 0);Npair+=1
  out[k]={'ratioSkill':1-s/d if d else None,'concordance':c if Npair else None,'pairs':Npair}
 return out
names=('convL1','relativeMax','fullPartial','profilePrincipal','profilePartial','signedPrincipal','signedTwoGrade')
S={'all':skills(records,names)}
for p in sorted({x['order']for x in records}):S['p'+str(p)]=skills([x for x in records if x['order']==p],names)
for n in MODELS:S['omit-'+n]=skills([x for x in records if x['id']!=n],names)
QSUM={k:quant([x[k]for x in records if k in x])for k in ('rho','fullUpperOverLower','profileUpperOverLower','euclideanProxyOverFullUpper','euclideanProxyOverProfileUpper','fullStageTailUpperOverLower','profileStageTailUpperOverLower','euclideanProxyOverFullStageTailUpper','euclideanProxyOverProfileStageTailUpper','fullStageTailImprovement','profileStageTailImprovement')}
summ={'counts':dict(checks),'quantiles':QSUM,'skills':S,'methods':len(MS),'treesThroughN':sum(len(a)for a in TS.values())}
def compact_mass(t):
 return {'full':{str(n):outball(x)for n,x in t['F'].items()},
 'arityGroups':{str(n):{str(k):outball(v)for k,v in x.items()}for n,x in t['G'].items()}}
res={'sourceHashes':PIN,'masses':{k:compact_mass(t)for k,t in TAB.items()},'profiles':profiles,'records':records,'summary':summ}
raw=json.dumps(res,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
print('RESULT SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
print('SUMMARY',json.dumps({k:v for k,v in summ.items()if k!='skills'}),flush=True)
for k,v in S.items():print('SKILL',k,json.dumps(v),flush=True)
if args.out:
 with gzip.GzipFile(args.out,'wb',mtime=0)as f:f.write(raw)

# Execute after improved stage-tail replay on its in-memory records.

# Secondary interval-aware analysis: avoid treating partial/lower
# sums as exact full envelopes. Actual errors remain archived proxies.
def interval_skill(rows,field):
 D=collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(list)))
 for x in rows:D[x['domain']][x['id']][(x['state'],x['div'],x['order'])].append(x)
 B={}
 for dom,m in D.items():
  A={}
  for mid,z in m.items():
   blocks=[]
   for k,xx in z.items():
    v=[(a,b)for a,b in itertools.combinations(xx,2)if a['family']!=b['family']and a['actualRMS']!=b['actualRMS']
       and a.get(field)and b.get(field)and Q(a[field][0])>0 and Q(b[field][0])>0]
    if v:blocks.append(v)
   if blocks:A[mid]=blocks
  if A:B[dom]=A
 den=emin=emax=ranklo=rankhi=known=correct=0.;N=0
 for dom,m in B.items():
  for mid,blocks in m.items():
   for v in blocks:
    w=1/(len(B)*len(m)*len(blocks)*len(v))
    for a,b in v:
     r=math.log(a['actualRMS']/b['actualRMS'])
     a0,a1=map(Q,a[field]);b0,b1=map(Q,b[field]);l,u=math.log(float(a0/b1)),math.log(float(a1/b0))
     assert l<=u
     den+=w*r*r;emin+=w*(0 if l<=r<=u else min((r-l)**2,(r-u)**2));emax+=w*max((r-l)**2,(r-u)**2);N+=1
     if l>0 or u<0:
      known+=w;ok=int(r*l>0 if l>0 else r*u>0);correct+=w*ok;ranklo+=w*ok;rankhi+=w*ok
     else:rankhi+=w
 return {'pairs':N,'proxyRatioSkillRange':[1-emax/den,1-emin/den]if den else None,
         'definiteRankingWeight':known,'definiteRankingConcordance':correct/known if known else None,
         'overallConcordanceRange':[ranklo,rankhi]}
for f in ('fullStageTailBounds','profileStageTailBounds'):
 print('INTERVAL SKILL',f,json.dumps(interval_skill(records,f)),flush=True)
 for p in (4,5,6,7,8):print('INTERVAL ORDER',p,f,json.dumps(interval_skill([x for x in records if x['order']==p],f)),flush=True)
