#!/usr/bin/env python3
"""Control exceptional primes by comparing full-tensor coordinate ideals at different rational f."""
from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
import io,sys,json,math,hashlib
import sympy as S
here=Path(__file__).resolve().parent
rr=Path(sys.argv[1])if len(sys.argv)>1 else here.parent
# Build the fixed-line rational equations once.
src=(here.parent/'erk10-fifteen-cofinite-bounds/degree.py').read_text()
src=src.replace('c=(10*t-6)/3; f=(94*t-13)/117; d=-(one+t)/2','c=-2*one; f=t-one/9; d=-one/2')
ns={};sy0=sys.argv[:];sys.argv=['-']
with redirect_stdout(io.StringIO()):exec(compile(src,'degree.fixed.py','exec'),ns)
from fractions import Fraction as Fr
U0,De,Ss,Pb,HH=map(ns.__getitem__,['U','Delta','S0','P0','rad'])
Y=S.symbols('Y')
def spec(z,t):
 o=S.Poly(0,Y,domain=S.QQ)
 return sum((S.Poly.from_dict({(j,):S.Rational(v.numerator,v.denominator)*t**i},(Y,),domain=S.QQ) for (i,j),v in z.items()),o)
sys.path.insert(0,str(rr/'erk10-fifteen-nonorigin-center'));from tower import Ext
def rels(t):
 u,ds,ss,pp,rad=[spec(z,t)for z in [U0,De,Ss,Pb,HH]]
 sc=[F(u.LC()),F(u.discriminant()),F(u.resultant(ds)),F(u.resultant(rad))]
 assert all(sc)
 I=math.prod(abs(q.numerator)*q.denominator for q in sc)
 u=u.monic();A=[F(u.nth(i))for i in range(4)];K=Ext(F,A,'R');r=K.variable()
 def eva(z):
  v=K(0)
  for x in z.all_coeffs():v=v*r+F(x)
  return v
 den=eva(ds);s=eva(ss)/den;b=eva(pp)/den;tail=[A[1]+r*(A[2]+r),A[2]+r,K(1)]
 def coord(x):
  v=K(x);return [F(v.x[i])if i<len(v.x)else F(0) for i in range(3)]
 a={'R':list(map(str,A)),'g':[[str(w)for w in coord(z)]for z in tail],
    'a':[[list(map(str,coord(z))),['0']*3]for z in [b,-s,K(1)]]}
 # Normalized order-11 bush is -11 times the moment of the ten distinct quadrature sites.
 def mul(x,y):
  o=[K(0)]*(len(x)+len(y)-1)
  for i,v in enumerate(x):
   for j,w in enumerate(y):o[i+j]+=v*w
  return o
 c,d,e,f=F(-2),F(-1,2),F(-1,1130),F(t)-F(1,9)
 z=mul([b,-s,K(1)],tail)
 for y in [0,1,c,d,e,f]:z=mul(z,[-K(y),K(1)])
 bush=-11*sum((v*F(1,j+1) for j,v in enumerate(z)),K(0))
 assert len(z)==11 and bush
 return {'relations':a,'normalized_order11_bush_defect':[[list(map(str,coord(bush))),['0']*3],[['0']*3,['0']*3]]},I,f
prev=(here.parent/'erk10-fifteen-cofinite-physical-bound/vertical.py').read_text()
start=prev.index("K=Ext(F,list(map(F,rels['R'])),'r')");stop=prev.index('dn={}')
basiscode=prev[start:stop].replace("c,f,d,e=map(F,('-2','-1/9','-1/2','-1/1130'))","c,f,d,e=F(-2),f0,F(-1,2),F(-1,1130)").replace("print('common rational coefficient-base denominator',Lc,'bit length',Lc.bit_length(),flush=True)",'')
a=prev.index('def audit(p):');b=prev.index('for p in arg.primes:')
evcode=prev[a:b].replace('q=F(u,x[1]);assert q;vals.append(q)','q=F(math.gcd(*x[0]),x[1]);assert q;vals.append(q)')
a=evcode.index("  print('exact physical excluded")
evcode=evcode[:a]+'  return D\n return True\n'
# A missing prime-independent integral base can affect every reference, so include its common denominators.
hns={'__file__':str(here.parent/'erk10-fifteen-cofinite-physical-bound/height.py')};sys.argv=['-',str(rr)]
with redirect_stdout(io.StringIO()):exec(compile((here.parent/'erk10-fifteen-cofinite-physical-bound/height.py').read_text(),'height.py','exec'),hns)
defs={i:q for q,i in hns['memo'].items()};targets=sorted(hns['den']);lin=[0]*12
from functools import lru_cache
G=0
for tval in [0,1,2,-1,3]:
 data,I0,f0=rels(tval);rels0=data['relations']
 env=dict(globals());env.update(dict(rels=rels0,data=data,f0=f0,I0=I0,defs=defs,targets=targets,lin=lin,lru_cache=lru_cache,ys=hns['ys'],C=hns['C'],math=math,F=F))
 exec(compile(basiscode,'full-array.py','exec'),env)
 bc=list(env['flat_json'](data['normalized_order11_bush_defect']));dd=math.lcm(*(x.denominator for x in bc));nn=math.gcd(*(int(x*dd)for x in bc))
 assert nn
 env['I0']=math.lcm(I0,abs(nn)*dd)
 exec(compile(evcode,'all-coordinate-guard.py','exec'),env)
 try:D=env['audit'](0)
 except (ZeroDivisionError,AssertionError):print('whole reference rejected; no use',tval,flush=True);continue
 G=math.gcd(G,D);print('reference shift',tval,'all-coordinate guard bits',D.bit_length(),'cumulative gcd bits',G.bit_length(),flush=True)
 if G.bit_length()<400 and tval in (1,2):break
assert G
print('joint physical exceptional divisors',S.factorint(G),flush=True)
Path(__file__).with_name('physical-common.hex').write_text(format(G,'x')+'\n')
