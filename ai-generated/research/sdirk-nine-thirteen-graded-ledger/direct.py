"""An independent dense-role and 15-rational-fibre verification; standard library only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from math import lcm
from hashlib import sha256
import sys,gzip,json
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def at(a,x):
 v=0
 for y in reversed(a):v=y+x*v
 return v
def run(path):
 data=gzip.decompress(path.read_bytes());j=json.loads(data);assert j['D8']==D and j['C3']==[4,3,-6,1]and j['PAY']==D[-1]**7
 r=j['roles']; atoms=j['atoms']; z=r['zero']; e=r['one'];I=range(13);F=range(14)
 assert atoms[z]==[1,[],[],[]]and atoms[e]==[1,[1],[],[]]and all(a[0]>0 and all(len(t)<=8 for t in a[1:])for a in atoms)
 A=r['A'];w=r['w'];P={i:(p,s)for i,p,s in r['pairs']};assert set(P)=={1,3,6,8,10}
 level=[0,1,1,2,2,3,4,4,5,5,6,6,7]
 assert all(a==r['gamma'] if h==i else level[i]<level[h]or a==z for h,row in enumerate(A)for i,a in enumerate(row))
 assert r['unit']==[e if i-1 not in P else z for i in I]+[e]
 L,H,FC,LC,Q=[{int(n):v for n,v in r[k].items()}for k in('low','high','high_coordinates','low_coordinates','primitive')]
 assert [len(L[k])for k in range(1,5)]==[1,1,2,3]and [len(H[k])for k in range(5,10)]==[9,6,4,2,1] and L[1]==[r['unit']]
 V={(n,t):v for n,t,v in r['acts']};T={(n,t):v for n,t,v in r['adj']}
 mul={}
 for type,n,i,entries in r['muls']:
  m=[[z]*14 for _ in F]
  for a,b,v in entries:m[a][b]=v
  mul[type,n,i]=m
 def norm(v):
  c=Counter()
  for a,i,h in v:
   if i!=z and h!=z:c[min(i,h),max(i,h)]+=a
  return sorted((a,i,h)for(i,h),a in c.items()if a)
 supplied=dict(j['raw']);checked={name:(v,N,bits,cost)for name,v,N,bits,cost in j['checked']};names=set();gated={}
 def pay(name,x,y=()):
  assert name not in names;names.add(name);v=norm([*x,*y]);assert v==norm(supplied[name]),name
  if v:
   u,N,bits,_=checked[name];assert v==sorted(map(tuple,u)) and len(u)==len(v)and all(i<=h and a for a,i,h in u)
   assert N==lcm(*(atoms[i][0]*atoms[h][0]for _,i,h in v))and len(bits)==3 and min(bits)>=2
   gated[name]=(v,N)
  else:assert name not in checked
 def dot(a,b,k=1):return [(k,x,y)for x,y in zip(a,b,strict=True)]
 def val(a):return [(-1,a,e)]
 def col(m,i):return [x[i]for x in m]
 for n in range(1,5):
  for a,X in enumerate(L[n]):
   lab=f'{n}_{a}';Y=V[n,a];assert Y[13]==X[13]
   for h in I:pay('forward_'+lab+'_'+str(h),dot(A[h],X[:13],n),val(Y[h]))
   for role,ab in [('lo',X),('act',Y)]:
    M=mul[role,n,a];role=('mul'if role=='lo'else 'amul')+'_'+lab
    for i in F:
     for h in F:
      if h in P and i==h+1:assert M[i][h]==ab[i]
      elif i in P and h==i+1:pay(role+'_mixed_'+str(i),[(-1,P[i][0],ab[h])],val(M[i][h]))
      elif i==h and i-1 in P:pay(role+'_sum_'+str(i-1),[(1,ab[i-1],e),(1,P[i-1][1],ab[i])],val(M[i][h]))
      elif i==h:assert M[i][h]==ab[i]
      else:assert M[i][h]==z
   pay('small_output_'+lab,dot(w,X[:13],n),val(X[13]))
 for n in range(2,10):
  u=0
  for i in range(1,5):
   k=n-i
   if not 1<=k<=4:continue
   for a,X in enumerate(L[i]):
    for v,Y in enumerate(L[k]):
     lab=f'{n}_{i}_{a}_{v}';M=mul['act',k,v]
     if n<=4:
      for h in F:pay('small_join_'+lab+'_'+str(h),dot(M[h],X),dot(LC[n][u],col(L[n],h),-1))
     else:
      Z=Q[n][u]
      for h in F:pay('boundary_vec_'+lab+'_'+str(h),dot(M[h],X),val(Z[h]))
      for t,B in enumerate(H[n]):pay('boundary_'+lab+'_'+str(t),dot(Z,B))
     u+=1
 for n in range(5,10):
  u=0
  for h in F:pay('dual_source_'+str(n)+'_0_'+str(h),[(n,w[h],e)]if h<13 else [(-1,e,e)],dot(FC[n][0],col(H[n],h),-1))
  for k in range(1,10-n):
   for a,Y in enumerate(L[k]):
    for B in H[n+k]:
     for left in [False,True]:
      u+=1;lab=f'{n}_{u}';M=mul['lo' if left else 'act',k,a]
      if left:
       Z=T[n,u]
       for h in I:pay('adj_'+lab+'_'+str(h),dot(B,col(M,h)),val(Z[h]))
      for h in F:
       X=dot(Z,col(A,h),n)if left and h<13 else dot(B,col(M,h))
       pay('dual_join_'+lab+'_'+str(h),X,dot(FC[n][u],col(H[n],h),-1))
  assert u+1==len(FC[n])
 assert names==set(supplied)and set(gated)==set(checked)
 # Each normalized numerator in q has degree <=14, since the two original
 # factors have degree <=7. Read at 15 distinct rational points; the candidate
 # quotient by D8 has degree <=6 iff its seventh forward differences vanish.
 xx=range(15);ds=[at(D,x)for x in xx];assert all(ds)
 model=[[tuple(at(f,x)for f in a[1:])for x in xx]for a in atoms]
 @lru_cache(maxsize=128)
 def mult(i,h):
  out=[]
  for (a,b,c),(d,e,f) in zip(model[i],model[h]):
   u=b*f+c*e;v=c*f
   out.append((a*d-4*u-24*v,a*e+b*d-3*u-22*v,a*f+b*e+c*d+6*u+33*v))
  return out
 for n,(v,N)in gated.items():
  s=[[0]*15 for _ in range(3)]
  for a,i,h in v:
   scale=j['PAY']*a*(N//(atoms[i][0]*atoms[h][0]))
   for l,t in enumerate(mult(i,h)):
    for k,x in enumerate(t):s[k][l]+=scale*x
  for y in s:
   assert all(b%d==0 for b,d in zip(y,ds)),n
   y=[b//d for b,d in zip(y,ds)]
   for _ in range(7):y=[b-a for a,b in zip(y,y[1:])]
   assert len(y)==8 and not any(y),n
 print('dense original row formulas reconstructed, including zero coordinates:',len(names))
 print('nontrivial sums over original atoms:',len(gated),'actual multiplication readouts',3*15*len(gated))
 print('15 integer abscissae per cubic coefficient; all eight seventh differences of the degree-at-most-six quotient vanish')
 print('zero on all roots of D8 and C3; no residue specialization or rank assumption')
 print('expanded source SHA256',sha256(data).hexdigest())
if __name__=='__main__':run(Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().with_name('ledger.json.gz'))
