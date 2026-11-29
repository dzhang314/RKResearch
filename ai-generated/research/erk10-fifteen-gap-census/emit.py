from pathlib import Path
from fractions import Fraction
import sys,math
here=Path(__file__).resolve().parent
source=(here.parent/'erk10-fifteen-cofinite-bounds/degree.py').read_text()
old='c=(10*t-6)/3; f=(94*t-13)/117; d=-(one+t)/2';assert source.count(old)==1
source=source.replace(old,'c=-2*one; f=t-one/9; d=-one/2')
ns={};exec(compile(source,'existing-degree-on-fixed-cd.py','exec'),ns)
def export(xs):
 D=math.lcm(*(int(n.denominator)for z in xs for n in z.values()));g=math.gcd(*(int(n*D)for z in xs for n in z.values()))
 for z in xs:
  yield [(i,j,int(n*D)//g) for (i,j),n in z.items()]
pols=list(export(ns['F']))+list(export([ns['Delta'],ns['S0'],ns['P0']]))
out=[]
for q in pols:
 out.append(str(len(q)));out.extend(f'{i} {j} {x}'for i,j,x in sorted(q))
(here/'coeffs.txt').write_text('\n'.join(out)+'\n')
