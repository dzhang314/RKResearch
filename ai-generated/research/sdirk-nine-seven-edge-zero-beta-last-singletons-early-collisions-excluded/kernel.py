from pathlib import Path
import certify,sys
name='SDIRK9EarlyClockCollision';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
def go():
 s='''module

public import Init

/-! Finite quartic Bézout identities on all marked duplicate-head components.
    The original orders, marked-degree reductions and infinity estimate are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9EarlyClockCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bezout (p : Nat) (a b u v : List Nat) : Bool :=
  (List.range 8).all fun x => (value a x p*value u x p+value b x p*value v x p)%p == 1
'''
 for p,q in((191,138),(233,35)):
  for j,(a,b,u,v)in enumerate(certify.run(p,q,False)):
   assert len(a)==len(b)==5 and max(len(u),len(v))<=4
   s+=f'theorem fibre{p}_{j} : bezout {p} {a} {b} {u} {v} = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('12 full-fibre quartic Bezout sums, degree at most seven checked at eight distinct residues each')
if __name__=='__main__':go()
