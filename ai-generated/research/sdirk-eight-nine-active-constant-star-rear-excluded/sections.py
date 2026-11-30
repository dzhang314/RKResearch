from projection import *
def vals(p):
 a,b=[{} for i in range(2)]
 for (x,w,j,s,t),e in p.to_dict().items():assert not (x or w);(a,b)[t].setdefault(s,{})[j]=e
 def pol(d):return qp([d.get(j,0) for j in range(max(d,default=-1)+1)])
 return [[pol(d.get(s,{})) for s in range(p.degrees()[3]+1)] for d in (a,b)]
class Section:
 def __init__(self,q):
  qq=vals(q);a,b=qq[0][0],qq[1][0];self.Q=(a*a-b*b/2 if a and b else a or b);self.Q=self.Q/self.Q.leading_coefficient()
  if a and b:
   h,v0,_=b.xgcd(self.Q);assert h.degree()==0;self.V=(-a*v0/h[0])%self.Q;assert (2*self.V**2-1)%self.Q==0 and (a+self.V*b)%self.Q==0;self.rational=False
  else:self.V=qp([]);self.rational=True
 def cv(self,q):
  a,b=vals(q)
  if self.rational:
   assert all(not x for x in a) or all(not x for x in b)
   if all(not x for x in a):a=b
   return self.trim([x%self.Q for x in a])
  return self.trim([(x+self.V*y)%self.Q for x,y in zip(a,b)])
 def trim(self,q):
  while q and not q[-1]:q.pop()
  return q
 def ix(self,z):
  h,a,_=z.xgcd(self.Q);assert h.degree()==0;return (a/h[0])%self.Q
 def rem(self,a,b):
  q=[*a];d=self.ix(b[-1])
  while len(q)>=len(b):
   n=len(q)-len(b);l=(q[-1]*d)%self.Q
   for j,f in enumerate(b):q[n+j]=(q[n+j]-l*f)%self.Q
   self.trim(q)
  return q
 def gcd(self,a,b):
  while b:a,b=b,self.rem(a,b)
  d=self.ix(a[-1]);return [(q*d)%self.Q for q in a]

def fields(fr):
 S,E,_,_,vs=orig(fr);_,qs=remove(fr)
 for nm,q,n in qs:
  if nm=='g':continue
  p,v0=({'sing':(20807,102),'quart':(20047,3669),'infty1':(20161,846)} if fr else {'sing':(20431,3429),'quart':(20129,2443),'infty1':(20071,1231)})[nm]
  assert sy.isprime(p) and 2*v0*v0%p==1;rr=uni(qmod(q,p,v0));assert rr.degree()==q.degrees()[2] and [(h.degree(),i) for h,i in rr.factor()[1]]==[(q.degrees()[2],1)]
  F=Section(q);A,B=F.cv(S),F.cv(E);da,db=len(A)-1,len(B)-1
  if nm=='sing':
   D,N=F.cv(vs['den']),F.cv(vs['num']);lin=F.gcd(D,N);assert len(lin)==2 and lin[-1]==1;z=-lin[0]
   def at(a):
    y=qp([])
    for w in a[::-1]:y=(z*y+w)%F.Q
    return y
   assert not at(D) and not at(N)
   for q0 in (A,B):assert not at(q0) and not at([h*i for i,h in enumerate(q0) if i])
   # Independent full-degree specialization bounds the original common multiplicity.
   p=30119;v0=4375;fs=uni(qmod(q,p,v0));hs=sorted([(int(g),n) for g,n in fs.roots()]);assert hs and all(n==1 for j,n in hs)
   for gg,n0 in hs:
    pol=lambda P:nmod_poly([sum(int(c)*pow(gg,j,p) for (j,k),c in P.to_dict().items() if k==i)%p for i in range(P.degrees()[1]+1)],p)
    a,b=map(lambda G:pol(qmod(G,p,v0)),(S,E));assert (a.degree(),b.degree(),a.gcd(b).degree())==(8,11,2)
   assert (da,db)==(8,11);print('original singular field common fourth is exactly the double forbidden base',fr,F.Q.degree(),da,db,flush=True)
  else:
   common=F.gcd(A,B);slope=F.cv(vs['sig']);assert not F.rem(slope,common)
   assert (da,db,len(common)-1)==((7,11,2) if nm=='quart' else (6,8 if fr else 10,1))
   print('original finite-fourth gcd divides the actual quintic slope',fr,nm,F.Q.degree(),da,db,len(common)-1,flush=True)
