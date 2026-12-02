from direct import run,Poly
from pathlib import Path
import sys
n='SDIRK9ThirdFifthRequiredPole'
def main():
 s='module\n\npublic import Init\n\nset_option maxRecDepth 8192\n\n/-! Finite Bezout controls for the original regular fifth projection. -/\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n'
 s+='def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun c a => (c + x*a)%p) 0\n'
 for p,q in ((65537,3669),(786433,744278)):
  f=run(p,q,False);a=f[0];b=sum(f[1:],Poly([],p));h,u,v=a.xgcd(b);assert h.is_one()
  for label,z in zip('ABUV',(a,b,u,v)):s+=f'def {label}{p} : List Nat := {list(map(int,z))}\n'
  cap=max((a*u).degree(),(b*v).degree());assert cap==121<p
  s+=f'def check{p} (x : Nat) : Bool := (hor A{p} x {p} * hor U{p} x {p} + hor B{p} x {p} * hor V{p} x {p}) % {p} == 1\n'
  for k in range(0,cap+1,8):s+=f'theorem unit{p}_{k} : (List.range {min(8,cap+1-k)}).all (fun j => check{p} (j+{k})) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';t=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit' in sys.argv:t.write_text(s)
 else:assert t.read_text()==s
 print('two degree-121 polynomial Bezout identities, each with 122 evaluations in 16 public finite windows')
if __name__=='__main__':main()
