"""Independent stdlib literal quadrature matrices. Two completely split places of the last two degree-four constraints."""
def run(p,q):
 I=7*q%p;c=3*q%p;T=(I+2)%p;iv=lambda a:pow(a%p,-1,p)
 ev=lambda f,x:sum(t*pow(x,i,p)for i,t in enumerate(f))%p
 def plus(f,g):
  return [((f[i]if i<len(f)else 0)+(g[i]if i<len(g)else 0))%p for i in range(max(len(f),len(g)))]
 def prod(f,g):
  v=[0]*(len(f)+len(g)-1)
  for i,a in enumerate(f):
   for j,b in enumerate(g):v[i+j]=(v[i+j]+a*b)%p
  return v
 def hat(f):
  v=[0]+[a*iv(i+1)%p for i,a in enumerate(f)]
  v[0]=-ev(v,-1)%p;return v
 def strict(f):return plus(hat(f),[-a for a in f])
 def mu(j,f):
  for _ in range(j):f=strict(f)
  return ev(hat(f),T-1)*iv(T)%p
 def rank(A):
  a=[[v%p for v in l]for l in A];r=0
  for i in range(len(a[0])):
   j=next((j for j in range(r,len(a))if a[j][i]),None)
   if j is None:continue
   a[r],a[j]=a[j],a[r];v=[t*iv(a[r][i])%p for t in a[r]];a[r]=v
   for j in range(r+1,len(a)):a[j]=[(x-y*a[j][i])%p for x,y in zip(a[j],v)]
   r+=1
   if r==len(a):break
  return r
 L=strict(strict(strict([1])));roots=[x for x in range(p)if not ev(L,x)];uv=[x for x in range(p)if (x*x-2*x-1)%p==0];assert len(roots)==3 and len(uv)==2
 sites=[I]+roots;assert len(set(sites))==4 and c not in sites and not set(uv)&set(sites)
 l3=[mu(3,[0]*j+L)for j in range(3)];a=(l3[2]-c*l3[1])*iv(l3[1]-c*l3[0])%p
 V=(l3[1]-a*l3[0])%p;lam=mu(7,[1]);assert a!=c and V and lam and ev(L,c)
 # Eleven unknown individual readings: five R4 and six R3. Impose their true proportionality by the tall and first-mark values.
 def table(x,y,activec=False):
  head=uv+[x,y,c];later=head+[a];A=[]
  for j in range(5):A.append([pow(z,j,p)for z in head]+[0]*6+[mu(4,[0]*j+[1])])
  for j in range(6):A.append([0]*5+[pow(z,j,p)for z in later]+[mu(3,[0]*j+[1])])
  row=[0]*12;row[4]=-V;row[5+4]=lam*(c-a);A.append(row)
  if activec:
   row=[0]*12;row[4]=ev(L,c);row[-1]=lam;A.append(row)
  return rank(A)>rank([v[:-1]for v in A])
 for x in sites:
  for y in sites:assert table(x,y)
 yc=[]
 for x in sites:
  # Even over the algebraic closure, an original active-c cardinal is affine in y.
  def resid(y):
   U=[1]
   for z in uv+[x,y]:U=prod(U,[-z,1])
   return (ev(L,c)*mu(4,U)-lam*ev(U,c))%p
  A=resid(0);B=(resid(1)-A)%p;assert B
  y=-A*iv(B)%p;assert resid(y)==0 and table(x,y,True);yc.append(y)
 for X in sites+[c]:
  # Five moments after removing a known anchor and its possible single companion.
  Q=prod([-a,1],[-X,1]);vv=[mu(2,[0]*j+Q)for j in range(5)]
  assert rank([[vv[j+k]for k in range(3)]for j in range(3)])==3
 # Literal identity control with cross-height collision c, no inverse in a gap.
 fixtures=0
 for x,y in ((c,roots[0]),(roots[0],c),(a,c),(c,a),(a,a)):
  U=[1]
  for z in uv+[x,y]:U=prod(U,[-z,1])
  for s in (0,7,19):
   h=uv+[x,y,c];F=3;j4=[2,5,9,11,17];j3=[5,7,9,13,s,4]
   l4=sum(v*ev(U,z)for z,v in zip(h,j4));l3sum=sum(v*(z-a)*ev(U,z)for z,v in zip(h+[a],j3))
   assert (j4[-1]*F*l3sum-(c-a)*s*F*l4)%p==0;fixtures+=1
 print('literal original moment systems at',p,q,'two distinct first shifts, four split exceptional anchors',sites,'clean partner',a,'16 two-anchor rank vetoes; active singleton companion candidates',yc,'4 further rank vetoes, five Hankel ranks 3 and',fixtures,'collision-safe fixtures')
if __name__=='__main__':run(193,143);run(263,108)
