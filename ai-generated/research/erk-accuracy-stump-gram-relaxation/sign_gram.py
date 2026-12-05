"""Exact rank-one graded Gram saturation test by GF(2) sign equations."""
from core import *
from gram import *
def verify_sign_gram(n,e,s):
 H=Geometry(n);ss={int(k):list(map(int,v))for k,v in s.items()}
 assert all(len(ss[k])==d and all(a in (-1,1)for a in ss[k])for k,d in H.d.items())
 assert all(not x or (x>0)==(v>0)for x,v in zip(e,ss[n]))
 for z in H.contexts:
  a,b=z['inputGrade'],z['outputGrade'];m=z['map'];r=[ss[a][i]*ss[b][j]for i,j in enumerate(m)]
  assert len(set(r))==1
 return True
def sign_gram(n,e):
 H=Geometry(n);var={z:i for i,z in enumerate(H.diags)};B={}
 def eq(m,r):
  while m:
   k=m.bit_length()-1
   if k not in B:B[k]=(m,r);return True
   v,w=B[k];m^=v;r^=w
  return r==0
 for i,x in enumerate(e):
  if x and not eq(1<<var[n,i],int(x<0)):return None
 for z in H.contexts:
  a,b=z['inputGrade'],z['outputGrade'];q=z['map']
  for i,j in enumerate(q[1:],1):
   m=(1<<var[a,0])^(1<<var[b,q[0]])^(1<<var[a,i])^(1<<var[b,j])
   if not eq(m,0):return None
 x=0
 for k,(v,r)in sorted(B.items()):
  if ((x&v).bit_count()&1)!=r:x|=1<<k
 S={str(k):[(-1 if x>>var[k,i]&1 else 1)for i in range(d)]for k,d in H.d.items()}
 assert verify_sign_gram(n,e,S);return S
def gap_sign(t):
 # Full-support grade-five relaxation obstruction; unary factors and all
 # other root factors positive, binary child-size pairs (1,2),(1,3) negative.
 a=math.prod(gap_sign(z)for z in t)
 if len(t)==2 and sorted(map(size,t))in ([1,2],[1,3]):a=-a
 return a
if __name__=='__main__':
 P=gzread(BASE/'profiles.json.gz');out={}
 for k,z in P['profiles'].items():
  n=z['grade'];e=list(map(Q,z['coefficients']));S=sign_gram(n,e)
  if S is not None:out[k]={'grade':n,'signs':S}
 for n in range(2,10):
  all0=[k for k,z in P['profiles'].items()if z['grade']==n];print(n,len(all0),'exact sign Gram',sum(k in out for k in all0),flush=True)
 dump(BASE/'sign-certificates.json',out)
 e=[Q(gap_sign(t))for t in trees(5)];s={str(k):[gap_sign(t)for t in trees(k)]for k in range(1,6)}
 assert verify_sign_gram(5,e,s)
 dump(BASE/'relaxation-gap-control.json',{'grade':5,'conventionalCoefficients':list(map(str,e)),'exactL1':'9','signGram':s,'sdpValue':'9','euclideanUpper':'89999/10000'})
 print('gap signs',list(map(str,e)))
