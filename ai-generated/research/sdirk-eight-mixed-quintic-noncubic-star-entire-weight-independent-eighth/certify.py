"""Two rigorous characteristic-zero heights, all irreducibles, and two full place checks per original factor."""
from nc_full_sections import *
here=Path(__file__).resolve().parent
def savecases(ff):
 answer=[]
 for cf,e in sorted(ff,key=lambda x:key(*x)):
  k=key(cf,e);assert k in PL;compact={'key':list(k),'digest':sha256(repr(cf).encode()).hexdigest(),'images':{str(m):[int(x%m) for x in cf] for m,tt in PL[k]}}
  if k[:2] in TAGS:compact['original']=cf
  answer.append(compact)
 assert len(answer)==17 and {tuple(a['key']) for a in answer}==set(PL)
 return answer
def heights():
 from nc_full_height import crtu,test0
 from heights2 import ratnorm
 test0();F,P,G,o=elems();a,b=crtu(P[0],P[1],'mass0/mass1'),crtu(P[1],P[3],'mass1/shape0')
 assert [[p.degree() for p in x] for x in (a,b)]==[[2681]*3,[3084]*3]
 A,B=ratnorm(a),ratnorm(b);A=A//A.content();B=B//B.content();d=A.gcd(B);assert [A.degree(),B.degree(),d.degree()]==[8043,9252,3807];print('exact rational norm and common degrees',A.degree(),B.degree(),d.degree(),flush=True)
 c,sq=d.factor_squarefree();fct=[];back=fmpz_poly([c])
 for q,e in sq:
  g,fa=q.factor();qq=fmpz_poly([g])
  for w,j in fa:
   assert j==1;qq*=w;fct.append((list(map(int,w.coeffs())),int(e)))
  assert q==qq;back*=q**e
 assert back==d;print('complete irreducible height strata',sorted((len(cf)-1,e) for cf,e in fct),flush=True)
 return savecases(fct)
def lean():
 name='SDIRK8GenuineMixedQuinticEntireNoncubicStarEighth';s='''module

public import Init

/-! Source-bound finite-place unit receipts for the entire genuine noncubic-star quintic eighth sector. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticEntireNoncubicStarEighth

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤20 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤40) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (40*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 assert len(TR)==9
 for (p,n,k),ls in sorted(TR.items()):
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'Empty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
def report(cs,emit):
 pp=here/'terminal-components.json';js=json.dumps(cs,separators=(',',':'))+'\n'
 if emit:pp.write_text(js)
 else:assert pp.read_text()==js
 sol(cs);n,s=lean();lp=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if emit:lp.write_text(s)
 else:assert lp.read_text()==s
 print('all 17 original irreducibles excluded at two places; no coprimality or original endpoint weight equality',flush=True)
if __name__=='__main__':report(heights(),os.environ.get('RK8_EMIT')=='1')
