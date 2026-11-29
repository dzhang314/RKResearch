"""Generate/check only the terminal coefficientwise witnesses; the mathematical bridge is described in README.
RK8_PART=exceptions|middle|fourth|remaining; RK8_EMIT=1 regenerates Lean; the default verifies.
Optional --graph DIR is accepted by the published source import."""
from zero_fifth import *
from middle_reflected import *
from sympy import sqrt_mod
import ast
MODS={'exceptions':'SDIRK8CoprimeQuarticReflectedExceptionalFibers','middle':'SDIRK8CoprimeQuarticStarGapReflectedMiddle','fourth':'SDIRK8CoprimeQuarticStarGapReflectedFourth','remaining':'SDIRK8CoprimeQuarticStarGapReflectedOtherEarly'}
def rows(part,alt=False):
 if part=='exceptions':
  p=3001 if alt else 1129
  for a in rankrows(p):yield p,*a
  p=65537 if alt else 3001
  for a in zrows(p)+z5rows(p):yield p,*a
  return
 p=65521 if alt else 65537
 if part=='middle':
  for a in midall(p):yield p,*a
 elif part=='fourth':
  for a in maincheck('fourth',4,p,0):yield p,*a
 else:
  V=int(sqrt_mod(2,p))
  for i,vv in ((2,V),(2,-V),(5,0)):
   for a in maincheck('all',i,p,vv):yield p,*a
def vectors(p,N,W):
 h,U0,V0=N.xgcd(W);assert h==1 and N*U0+W*V0==1
 a,b,u,v=[[int(i) for i in q.coeffs()] for q in (N,W,U0,V0)];digit=[0]*max(len(a)+len(u)-1,len(b)+len(v)-1)
 for xx,yy in ((a,u),(b,v)):
  for i,z in enumerate(xx):
   for j,w in enumerate(yy):digit[i+j]+=z*w
 digit[0]-=1;assert all(i>=0 and i%p==0 for i in digit);return [a,b,u,v,[i//p for i in digit]]
def main():
 part=os.environ.get('RK8_PART','exceptions');name=MODS[part];path=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean');emit=os.environ.get('RK8_EMIT')=='1';text=[];aa=[]
 header="""import Init
/-! Terminal full-degree finite-field Bézout identities. The mathematical tableau hypotheses and original-field transfer are in the companion proof. -/
namespace RKCert.Portable.NAME
set_option maxRecDepth 180000
set_option maxHeartbeats 60000000
private def radix : Nat := 2^48
private def enc (xs : List Nat) : Nat := xs.foldr (fun x a => x+radix*a) 0
private def get (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
private def cert (p n m a0 b0 : Nat) (d : List (List Nat)) : Bool :=
  match d with
  | [f,q,a,b,h] =>
    f.length == n+1 && get f n == a0 && q.length == m+1 && get q m == b0 &&
    a.length ≤ m && b.length ≤ n && h.length ≤ n+m &&
    [f,q,a,b].all (fun z => z.all (fun i => decide (i<p))) &&
    h.all (fun i => decide (p*i+1<radix)) &&
    decide ((n+m+2)*(p-1)^2<radix) &&
    enc f * enc a + enc q * enc b == 1+p*enc h
  | _ => false
""".replace('NAME',name)
 for p,tag,N,W in rows(part):
  vs=vectors(p,N,W);aa.append(tag);text.append('private def '+tag+' : List (List Nat) := '+str(vs));text.append(f'theorem {tag}Unit : cert {p} {N.degree()} {W.degree()} {int(N.leading_coefficient())} {int(W.leading_coefficient())} {tag} = true := by decide')
 assert len(aa)==len(set(aa));code=header+'\n'.join(text)+'\nend RKCert.Portable.'+name+'\n'
 if emit:path.write_text(code)
 else:assert path.read_text()==code
 sec=list(rows(part,True));assert len(sec)==len(aa);print('complete primary and independent-prime certificate counts',part,len(aa),len(sec),flush=True)
if __name__=='__main__':main()
