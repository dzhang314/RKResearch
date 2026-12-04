from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import os,sys,hashlib
base=Path(__file__).resolve().parent.parent/'dirk14-fourteen-mark-real-rank-sixteen-order-eleven'
if not base.exists():base=Path(os.environ['RK_RESEARCH_DIR'])/base.name
mf=(base/'SHA256SUMS').read_bytes();assert hashlib.sha256(mf).hexdigest()=='c25bbbd88efa95cb22168db035d3e51fc961d761ae3945272415cbb5319a5c62'
for ln in mf.decode().splitlines():
 hh,fn=ln.split();assert hashlib.sha256((base/fn).read_bytes()).hexdigest()==hh
sys.path.insert(0,str(base))
sp=spec_from_file_location('fourteen_eleven',base/'replay.py');g11=module_from_spec(sp);sp.loader.exec_module(g11)
A20,A,M,O,Z=g11.A20,g11.A,g11.M,g11.O,g11.Z
c,w,f,h,B16,b16,target=g11.c,g11.w,g11.f,g11.h,g11.B16,g11.b16,g11.target
nz,adj,sole,dot,profiles,trees,den,size=g11.nz,g11.adj,g11.sole,g11.dot,g11.profiles,g11.trees,g11.den,g11.size
Y=[1-x for x in c]
mult=Y[18]**2/nz(6*f[18])
r=[mult*ww*ff*yy for ww,ff,yy in zip(w,f,Y)]
diff=[v-z for v,z in zip(r,adj(2,A20))]
assert all(0 in x for x in diff[-2:])
M3=M([[w[i]*Y[i]**k for i in range(17,20)]for k in range(3)])
u=sole(M3,[0,0,1])
A1=[a.copy()for a in A20]
for i in range(17,20):
 for j in range(18):A1[i][j]+=u[i-17]*diff[j]
for v,z in zip(adj(2,A1),r):assert 0 in v-z
rr=[adj(3,A1),[sum((r[i]*A1[i][k]for i in range(20)),Z)for k in range(20)]]
ls12=[sole(b16,[-dot(row,v)for v in B16])for row in rr]
km=M([[w[i]*Y[i]**k for i in range(15,20)]for k in range(4)]+[r[15:]])
assert A('7.5520e-13')<km.det()<A('7.5521e-13')
print('five terminal patterns: determinant in (7.5520,7.5521)e-13')
zs12=[sole(km,[0,0,0,int(k==0),int(k==1)])for k in range(2)]
A12=[a.copy()for a in A1]
for i in range(15,20):
 for j in range(16):A12[i][j]+=sum((zs12[k][i-15]*ls12[k][j]for k in (0,1)),Z)
def close(z,t='1e-8'):assert 0 in z and abs(z)<A(t),z
def report():
 for i,row in enumerate(A12):
  assert all(a==Z for a in row[i+1:])
 for j in (0,1):
  for z in adj(j,A12):close(z)
 for x,y in zip(adj(2,A12),r):close(x-y)
 rA=[sum((r[i]*A12[i][j]for i in range(20)),Z)for j in range(20)]
 d3=adj(3,A12)
 for v in B16:close(dot(rA,v));close(dot(d3,v));close(dot(r,v))
 V=profiles(A12);Vo=profiles(A20)
 for n in range(1,9):
  for t in trees(n):
   for x,y in zip(V(t),Vo(t)):close(x-y)
 for n in range(1,10):
  for t in trees(n):close(dot(r,V(t)))
 print('lower triangular; two full adjoints unchanged; D2=prescribed row; D3 and D2 A vanish on 16 actual columns; 200 previous profiles and all size<=9 D2 evaluations checked')
 total=0
 for n in range(1,13):
  for t in trees(n):close(dot(w,V(t))-O/den(t),'4e-12');total+=1
 assert total==7813
 t=(((), (), ()), (((), (), (), (), (), ()),))
 assert size(t)==13
 err=dot(w,V(t))-O/den(t)
 assert A('2.5811e-6')<err<A('2.5813e-6')
 print('7813 original tree weights through twelve; literal size-13 discrepancy in (2.5811,2.5813)e-6')
 def low(n):
  return [[x**j for x in c]for j in range(n)]+[h,[z*z for z in h]]+[[z*x**j for z,x in zip(f,c)]for j in range(n-4)]+[[z*z*x**j for z,x in zip(f,c)]for j in range(n-8)]+[[a*x**j for a,x in zip([Z]*9+v,c)]for v in target[:2]for j in range(n-7)]
 for n,ix,lo,hi in [(9,[0,9,18,12,10,19,3,15,8,1,16,20,2,11,17,5,7,13],'1.522e-46','1.523e-46'),(10,[1,10,20,11,13,22,19,0,7,17,3,12,18,21,2,9,23,25,4],'3.081e-50','3.082e-50'),(11,[27,11,12,7,26,0,14,1,21,13,3,19,24,10,20,23,2,29,5,22],'-6.980e-54','-6.978e-54')]:
  cols=low(n);z=M([cols[k][:len(ix)]for k in ix]).det()
  assert A(lo)<z<A(hi)
  if n<=10:
   for v in cols:close(dot([x*y for x,y in zip(w,f)],v))
 print('fixed low products have ranks at least 18,19,20 through sizes 9,10,11; size-ten annihilator is exactly span(b times f)')
 for n,ix,lo,hi in [(10,[1,10,11,18,14,9,19,0,12,3,17,6,2,13,4,8,5,7,15],'-8.300e-63','-8.299e-63'),(11,[0,11,13,12,20,10,2,22,17,1,6,14,4,21,3,19,8,5,9,7],'1.486e-59','1.487e-59')]:
  cols=low(n)[:n+2+(n-4)+(n-8)];z=M([cols[k][:len(ix)]for k in ix]).det()
  assert A(lo)<z<A(hi)
 assert all(abs(c[i]-c[j])>A('.0629')for i in range(9,20)for j in range(9,i))
 v=M([[c[i]**j for j in range(5)]+[f[i]]for i in range(9,15)]).det()
 assert A('-4.825e-7')<v<A('-4.824e-7')
 print('strengthening: ranks 19/20 from c,h,h^2,f,f^2 alone; quartic interpolation on new 10-15 fails with determinant in (-4.825,-4.824)e-7')
if __name__=='__main__':report()
