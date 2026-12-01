"""Check the finite coefficient field, the exact Hilbert determinant and the literal sink collision polynomial."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_mat,fmpq,nmod_poly as F
import sys,json
D=Path(__file__).resolve().parent;a=SourceFileLoader('cleanSignedField',str(D.parent/'sdirk-eight-depth-eight-clean-long-donor-collisions/certify.py')).load_module()
def run():
 h=fmpq_mat([[fmpq(1,i+j+1)for j in range(4)]for i in range(4)]).det();assert h==fmpq(1,6048000);print('exact rational 4x4 moment determinant',h)
 jobs=[]
 for p,v in ((151,47),(383,138)):
  f=a.cover(p,v);u=F([1,-6,7],p);assert f.degree()==42 and u.gcd(f).is_one() and all(int(f(z))for z in [pow(2+t,-1,p)for t in (v,2-v)]);jobs.append([p,list(map(int,f)),list(map(int,u))])
  print('quadratic-base place',p,v,'full original degrees',f.degree(),u.degree(),'gcd 0')
 for p,v,g in ((1009,571,895),(1031,474,292)):
  cs,_=a.head(p,v,g);assert len(set([g]+cs))==8;assert cs[-1]==(1-g)%p
  print('oriented clock guard',p,'all seven other fixed long sites avoid its own signed source')
 return jobs
if __name__=='__main__':
 s=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
