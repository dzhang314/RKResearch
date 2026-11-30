"""Original rational height norms, guarded number-field divisions, finite proof and source-bound Lean export."""
from heights import full
from solve import *
from literal import digest
from pathlib import Path
import json,os

def sturm(cs):
 f=P(cs);g=f.derivative();x=[f,g]
 while x[-1].degree()>0:
  r=-(x[-2]%x[-1]);assert r;x.append(r)
 def cnt(negative):
  z=[(1 if a[a.degree()]>0 else -1)*((-1)**a.degree() if negative else 1) for a in x];return sum(a!=b for a,b in zip(z,z[1:]))
 return cnt(True)-cnt(False)
if __name__=='__main__':
 hs,qs,ff=full();cs=[[list(map(int,f.coeffs())),e] for f,e in ff];assert [(len(a)-1,a[-1],e) for a,e in cs]==[(27,205,3),(27,1,3),(9,10,24),(4,1,90),(1,1,504)] and cs[-1][0]==[1,1];d2=orig()[1];dq=P([co(d2,1,j).to_dict().get((0,0,0,0,0),0) for j in range(1+d2.degrees()[1])]);assert dq/dq[dq.degree()]==P(cs[-2][0]);assert all(h.degrees()==(2,759,0,0,0) for h in hs) and all(q.degree()==2277 for q in qs);print('exact real root counts before genuine final constraints',[(len(a)-1,a[-1],sturm(a)) for a,e in cs],flush=True);assert [sturm(a) for a,e in cs]==[9,13,5,0,1]
 here=Path(__file__).resolve().parent;js=json.dumps(cs,separators=(',',':'))+'\n';cf=here/'rational-heights.json';emit=os.environ.get('RK8_EMIT')=='1'
 if emit:cf.write_text(js)
 else:assert cf.read_text()==js
 for p,v,u0 in ((1031,279,316),(1783,79,191),(65521,181,34073)):
  for vv in (v,-v):
   n,rs=solve(p,vv,u0,cs,alt=(p==65521),heights=hs);nam='star'+('Plus' if vv>0 else 'Minus')+{1031:'Main',1783:'Control',65521:'Alternate'}[p];assemble(p,n,rs,nam,'trueCubicSharedFifth')
  if p==65521:print('third-place full parent digests',[digest(mr(z,p,u0)) for z in orig()[0]],flush=True)
 name='SDIRK8MixedQuinticStarCubicSharedEighth';s='''module

public import Init

/-! Full physical algebraic height supports for the cubic star fifth and one ordinary shared hole. -/
public section
namespace RKCert.Portable.'''+name+'''
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=64 ∧ h.length≤63 ∧ u.length≤63 ∧ v.length≤63 ∧ a.length≤127) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (128*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 assert len(TR)==6
 for (p,n,k),ls in sorted(TR.items()):
  assert len(ls[0])==64
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'CubicSharedEmpty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n';fp=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if emit:fp.write_text(s)
 else:assert fp.read_text()==s
 print('six complete residual degree-63 source-bound receipts: two cardinal places and one separate lost-fourth-pivot proof',flush=True)
