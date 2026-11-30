"""Full original integer quotient coordinates and field norm for every four-peg collision."""
from pathlib import Path
import itertools,os,json
from flint import fmpz_mpoly_ctx,fmpz_mat
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8SilentEighthLowerOrdinaryClockCount'
R=fmpz_mpoly_ctx.get(('z','u','X'),ordering='lex');z,u,X=R.gens();one=R.constant(1);Q=z*z-2;C=u**3-4*u*u-u+2
def red(f):return (f%Q)%C
def coords(f):
 d=red(f).to_dict();assert all(k==0 and i<2 and j<3 for i,j,k in d);return [int(d.get((i,j,0),0)) for i in range(2) for j in range(3)]
def coeff(f,k):return R.from_dict({(i,j,0):v for (i,j,q),v in f.to_dict().items() if q==k})
def emit(path,txt):
 if os.environ.get('RK8_EMIT')=='1':path.write_text(txt)
 else:assert path.read_text()==txt
def allrows():
 out={}
 for phase in ('star','arithmetic'):
  A=2+z;B=2-z if phase=='star' else 3+2*z
  for tag,p,q in [('A',A,B),('B',B,A)]:
   for e,name in [(0,'Last'),(1,'Ninth')]:
    delta=1+p+e*u;pe=[q,delta-1-u,delta-1,delta-1-2*u];P=one
    for x in pe:P=red(P*(X-x))
    assert P.degrees()[2]==4 and coeff(P,4)==1
    M=[red(sum((420//(j+k+1))*coeff(P,k)*delta**k for k in range(5))) for j in range(3)]
    assert all(420%(k+j+1)==0 for k in range(5) for j in range(3));V=red(M[0]*M[2]-M[1]**2);vec=coords(V)
    D=fmpz_mat([coords(V*z**i*u**j) for i in range(2) for j in range(3)]);n=int(D.det());rn=int(Q.resultant(C.resultant(V,1),0).to_dict().get((0,0,0),0));assert n==rn and n!=0
    # Full original Bezout/unit certificate in the number field: V * adj = n.
    adj=D.inv();ac=[int(adj[0,i]*n) for i in range(6)];mult=sum(ac[3*i+j]*z**i*u**j for i in range(2) for j in range(3));assert red(V*mult)==n
    out[phase+tag+name]=dict(m=[coords(j) for j in M],h=vec,n=n,adj=ac)
    print(phase,tag,name,'normalized 420^2-moment determinant',vec,'absolute field norm',n,flush=True)
 return out
def lean(D):
 s='''module

public import Init

/-! Original integer moment and norm/unit checks for all possible fixed head/end coincidences. -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 20000
abbrev K := List Int
def get (x : K) (i : Nat) : Int := x[i]?.getD 0
def add (a b : K) : K := (List.range 6).map fun i => get a i + get b i
def neg (a : K) : K := a.map Int.neg
def mul (a b : K) : K := Id.run do
  let mut s : K := [0,0,0,0,0,0]
  for i in List.range 6 do
    for j in List.range 6 do
      let z := i/3+j/3
      let u := i%3+j%3
      let w := get a i * get b j * (if z=2 then 2 else 1)
      let c : K := if u=0 then [1,0,0] else if u=1 then [0,1,0]
              else if u=2 then [0,0,1] else if u=3 then [-2,1,4] else [-8,2,17]
      s := add s ((List.range 6).map fun k => if k/3=z%2 then w*get c (k%3) else 0)
  return s
def gate (m0 m1 m2 h a : K) (n : Int) : Bool :=
  (add (mul m0 m2) (neg (mul m1 m1)) == h) &&
  (mul h a == [n,0,0,0,0,0]) && decide (n≠0)
'''
 for k,a in sorted(D.items()):
  for q,v in zip(('m0','m1','m2','h','adj'),a['m']+[a['h'],a['adj']]):s+='def '+k+q+' : K := '+str(v)+'\n'
  s+='theorem '+k+' : gate '+' '.join(k+t for t in ('m0','m1','m2','h','adj'))+' ('+str(a['n'])+') = true := by decide\n'
 return s+'end RKCert.Portable.'+NAME+'\nend\n'
if __name__=='__main__':
 D=allrows();emit(ROOT/'receipts.json',json.dumps(D,sort_keys=True,indent=1)+'\n');emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),lean(D))
