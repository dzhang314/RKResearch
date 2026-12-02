from pathlib import Path
import certify,sys,contextlib,io
n='SDIRK9ZeroBetaFourthClosure';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def go():
 s='''module

public import Init

/-! All six final univariate fibre Bezout certificates on all original split components.
    The product degree bound and original tableau transport are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaFourthClosure
def hor (cs : List Nat) (h p : Nat) : Nat := cs.foldr (fun c v => (c+h*v)%p) 0
def checks (p : Nat) (a b u v : List Nat) : Bool :=
  (List.range 8).all fun t => (hor a t p*hor u t p+hor b t p*hor v t p)%p == 1
'''
 for p,q,z in ((1663,1430,1592),(4073,1218,2995)):
  data=certify.run(p,q,z,False)
  for k,(a,b,_,u,v)in enumerate(data):
   assert len(a)==len(b)==5 and max(len(u),len(v))<=4
   s+=f'theorem fibre{p}_{k} : checks {p} {a} {b} {u} {v} = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('six original complete-component degree-at-most-seven Bezout identities checked on eight distinct inputs each')
if __name__=='__main__':go()
