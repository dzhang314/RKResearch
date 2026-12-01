"""Exact original-field division by the whole D9 cubic and two full remaining places."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import sys,json
D=Path(__file__).resolve().parent;root=D.parent;B=root/'sdirk-eight-depth-eight-dirty-six-boundary-fibres';dirty=SourceFileLoader('dirtyBoundaryParents',str(B/'certify.py')).load_module();old=dirty.old
from flint import fmpq_poly as Q,fmpz_poly as Z,nmod_poly as F,fmpq
quartic=Z([1,-20,180,-840,1680]);m=Q(quartic);assert quartic.factor()[1]==[(quartic,1)]
places=[(65537,42419),(786433,757788)]
def inverse(a):
 d,b,_=a.xgcd(m);assert d==Q([1]);return b%m
def original():
 a=[t%m for t in old.read('D42')];h=[t%m for t in old.read('D9')];assert len(a)==19 and a[-1] and len(h)==4 and h[-1];inv=inverse(h[-1]);h=[(t*inv)%m for t in h]
 expected=[Q([-6,100,-840,2240]),Q([3,-60,840,-2520]),Q([fmpq(17,2),-135,630,-1260]),Q([1])];assert h==expected
 rem=a.copy();out=[Q([])]*16
 for i in range(18,2,-1):
  c=rem[i];out[i-3]=c
  for j,v in enumerate(h):rem[i-3+j]=(rem[i-3+j]-v*c)%m
 assert all(not v for v in rem)and len(out)==16 and out[-1]==a[-1]
 return a,h,out
def run():
 a,h,out=original();checks=[];dots=[];print('irreducible original diagonal quartic; D42 v-degree 18, D9 v-degree 3, exact monic D9 divides and leaves v-degree 15',flush=True)
 for p,g in places:
  val=lambda z:int(F(list(map(int,z.numer())),p)(g))*pow(int(z.denom()),-1,p)%p;d9=F([val(z)for z in old.read('D9')],p);c=F([val(z)for z in h],p);assert d9.degree()==3 and d9.leading_coefficient()*c==d9 and c.gcd(c.derivative()).is_one()
  reg,pr=dirty.audit('4',p,g,out,quartic,h,a);assert pr[2:3]==[15]and pr[-1]==171
  checks.append(reg);dots.append(['4',p,g,reg[1],reg[2]])
  print('complete place',pr,'original D9 unit lead',int(d9.leading_coefficient()),'monic forbidden cubic',list(map(int,c)),'three roots',sorted(int(v)for v,n in c.roots()if n==1),flush=True)
 return checks,dots
if __name__=='__main__':
 for k,v in zip(('controls.json','direct-targets.json'),run()):
  j=json.dumps(v,separators=(',',':'))+'\n'
  if '--emit'in sys.argv:(D/k).write_text(j)
  else:assert(D/k).read_text()==j
