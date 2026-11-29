from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('arith_clock',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'/'direct.py');q=module_from_spec(sp);sp.loader.exec_module(q)
physical=q.physical;p=q.p;interp=q.interp;P=q.P;nmod_mpoly_ctx=q.nmod_mpoly_ctx;sha256=q.sha256
def run(g,term,digest):
 axis=2
 xs=[];data=[]
 for v in range(p):
  s=v;a=physical(g,s)
  if a is not None:xs.append(v);data.append(a)
  if len(xs)==46:break
 U=nmod_mpoly_ctx.get(('k','y','z'),p);K,Y,Z0=U.gens()
 def pol(vals,n):
  f=interp(xs[:n+1],vals[:n+1]);assert all(int(f(v))==a for a,v in zip(vals,xs))
  return U.from_dict({(i,0,0):int(q) for i,q in enumerate(f.coeffs())})
 def rz(k,n,z):return sum((pol([int(a[k][i]) for a in data],n)*Z0**i for i in range(z+1)),U.constant(0))
 h,j=rz(0,17 if axis==2 else 20,3),rz(1,20 if axis==2 else 22,4)
 F=sum((pol([int(a[2][0][i]) for a in data],2 if axis==2 else 4)*Y**i for i in range(3)),U.constant(0))
 ll=sum((pol([int(a[2][j+1][i]) for a in data],34 if axis==2 else 41)*Y**i*Z0**j for i in range(7) for j in range(5)),U.constant(0))
 rr=h.resultant(j,2)
 for i,n in enumerate((15,12,12,1,1,1,1,1,1,6)):
  if n:
   x0=pol([a[3][i]%p for a in data],3 if i==9 else 1);rr,rem=divmod(rr,x0**n);assert not rem
 if term:
  d=1-g-g*K;rr,rem=divmod(rr,d*d);assert not rem
 C=F.resultant(h.resultant(ll,2),1)
 def uni(v):return P([int(v.to_dict().get((i,0,0),0)) for i in range(v.degrees()[0]+1)])
 a,c=uni(rr),uni(C);b=c%a;d,h,j=a.xgcd(b);assert d==1 and a*h+b*j==1
 seq=[[int(v) for v in f.coeffs()] for f in (a,b,h,j)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
 print('p=1783 independent Gauss slice gamma',g,'46 clocks, nine fifths each, degree/LC',a.degree(),a.leading_coefficient(),c.degree(),c.leading_coefficient(),'Bezout',dig)
 assert dig==digest
if __name__=='__main__':
 run(1761, False, '8c2184b54e4fbe39ce3437514af8bb26d29d5391ed92199e0160f99e76b363fa')
 run(1649, False, 'ee20426fd69ef4311c4e01850470bb67d4f1646b65e5871bd3ed814bc819df79')
 run(1142, False, '97567e43f4f060fe4c9ee083a1e5464e2d878311329386682e3e1c88b7d473cc')
 run(1738, True, '26e452674c8f18bac682250236383c8d091bb834c103bbdd9fbf05b7c762bbc6')
