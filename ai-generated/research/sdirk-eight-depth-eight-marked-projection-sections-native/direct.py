"""Read the checked Lean integer banks and recompute all exact eliminations independently."""
import argparse,ast,re
from pathlib import Path
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z
ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path);args=ap.parse_args()
S=args.sources or Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
words='N NN NNN CN NC CNN NCN NNC CCN CNC NCC'.split()
C=MC.get(('g','y'));x,z=C.gens()
def file(n):return (S/(n+'.lean')).read_text()
def array(t,n):
 s=re.search(r'^def '+n+r' : ℕ→ZP\n((?:  \| \d+=>\[[^\n]*\]\n)+)',t,re.M)[1]
 return [Z(ast.literal_eval(v))for v in re.findall(r'=>(\[[^\n]*\])',s)]
def poly(t,n):return Z(ast.literal_eval(re.search('^def '+n+r' : ZP := (\[[^\n]*\])$',t,re.M)[1]))
def cell(w,k):
 t=file('SDIRK8MarkedCell'+w+'Data');d={}
 for j,i,v in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',t,re.M):
  for l,c in enumerate(ast.literal_eval(v)):
   idx=l,int(j);d[idx]=d.get(idx,0)+c*k**int(i)
 return C.from_dict(d)
def lift(p):return C.from_dict({(i,j):int(a)for j,q in enumerate(p)for i,a in enumerate(q)if a})
for tag,(i,j) in zip('ECL',[(1,2),(0,2),(0,1)]):
 hs=[];la=[]
 for k in (3,4):
  w={n:cell(n,k)for n in words}
  def val(a,b):
   t=list('NNN');t[i],t[j]=a,b;return w[''.join(t).replace('I','')]
  F=w['NNN'];d=val('I','N');assert d==val('N','I')
  a,b=val('C','N'),val('N','C')
  G=d*d*val('C','C')-d*(a*val('I','C')+b*val('C','I'))+a*b*val('I','I')
  nm=tag+str(k);t=file('SDIRK8MarkSec'+nm+'Data')
  U,V,literal=(lift(array(t,c+nm)) for c in 'uvp');result=poly(t,'r'+nm)
  assert F.degrees()[1]==3 and G.degrees()[1]==9 and G==literal
  assert F*U+G*V==lift([result])
  full=F.resultant(G,1);rat,rem=divmod(full,lift([result]));assert rem.is_zero() and rat.degrees()==(0,0) and not rat.is_zero()
  lc=Z([F.to_dict().get((a,3),0) for a in range(F.degrees()[0]+1)])
  hs.append(lc*result);la.append(result.degree())
 t=file('SDIRK8MarkSec'+tag+'GuardData')
 A,B,goal=[poly(t,name+tag)for name in ('alpha','beta','goal')]
 assert hs[0]*A+hs[1]*B==goal
 gcd=hs[0].gcd(hs[1]);assert gcd//gcd.content()==Z([0]*18+[1])
 assert goal==Z([0]*18+[goal[18]]) and goal[18]>0 and la==[90,90]
 print(tag,'both 3/9 section degrees, two original degree-90 determinants, both full coefficientwise two-variable identities and original guarded gcd g^18 exact; scalar multiplier bits',int(goal[18]).bit_length())
print('Six native witness tuples and three original-field guard triples read from their actual sources, never from the generator.')
