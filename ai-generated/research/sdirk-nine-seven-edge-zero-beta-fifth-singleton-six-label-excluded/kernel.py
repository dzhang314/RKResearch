from pathlib import Path
import contextlib,io,sys
import certify
n='SDIRK9FifthSixLabels';here=Path(__file__).resolve().parent;dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def make():
 s='''module

public import Init

/-! Finite reflected-quintic / sextic Bezout identities and true anchor nonvanishings. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FifthSixLabels
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000
def hor (a : List Nat) (t p : Nat) : Nat := a.foldr (fun c v => (c+t*v)%p) 0
structure Cert where
  f : List Nat
  j : List Nat
  u : List Nat
  v : List Nat
def ok (p : Nat) (a : Cert) : Bool :=
  (List.range 12).all (fun t => (hor a.f t p * hor a.u t p + hor a.j t p * hor a.v t p)%p == 1)
'''
 for p,q in [(263,108),(457,314)]:
  with contextlib.redirect_stdout(io.StringIO()):cc,marks=certify.place(p,q)
  for k in range(3):
   c=cc[k*8:k*8+8]
   for a,b,u,v in c:assert len(a)==len(b)<=7 and max(len(u),len(v))<=len(a)-1
   s+=f'def block{p}_{k} : List Cert := [\n'+',\n'.join('  ⟨'+', '.join(map(str,z))+'⟩'for z in c)+']\n'
   s+=f'theorem checked{p}_{k} : block{p}_{k}.all (ok {p}) = true := by decide\n'
  ls=[x for pair in marks for x in pair];s+=f'theorem anchors{p} : ({ls} : List Nat).all (fun a => a%{p} != 0) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('48 degree-at-most-eleven Bezout identities at 12 distinct inputs, and the 24 original numerical anchor readings')
if __name__=='__main__':make()
