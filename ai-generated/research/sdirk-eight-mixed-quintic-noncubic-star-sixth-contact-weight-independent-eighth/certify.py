from sixth import *
def lean():
 name='SDIRK8GenuineMixedQuinticNoncubicStarSixthNoncontact';s='''module

public import Init

/-! True sixth-stage noncontact at the noncubic star opening. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticNoncubicStarSixthNoncontact
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤16 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤32) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (32*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 assert len(TR)==6
 for (p,n,k),ls in sorted(TR.items()):
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'Empty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
if __name__=='__main__':
 here=Path(__file__).resolve().parent;emit=os.environ.get('RK8_EMIT')=='1';ff,hs=exact();p=here/'rational-height-components.json';js=json.dumps(ff,separators=(',',':'))+'\n'
 if emit:p.write_text(js)
 else:assert p.read_text()==js
 for p,v in ((977,106),(2711,972)):solve(p,v,ff,hs)
 name,data=lean();q=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if emit:q.write_text(data)
 else:assert q.read_text()==data
 print('six original-weight full-height receipts; complete actual sixth cubic noncontact',flush=True)
