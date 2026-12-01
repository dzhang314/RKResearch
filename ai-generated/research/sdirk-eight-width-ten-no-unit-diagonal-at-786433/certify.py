from original import *
def run(reverse=False):
 # Use the complete original list of diagonal factors, never guessed gamma values.
 z=make(reverse);_,js,_=alltests(reverse);W=list(zip(('S','G','H-','H+','E'),z+[js[0][0]]));gaussian(W);paths=collision(W)
 fs=moduli()
 for h in fs:
  K,g,P,pts,inf,ep,deg=section(W,h,reverse);n=h.degree()
  print('whole original same-point fibre: gamma degree, projected S/G degree, remaining finite bidegrees, projective line gcd degree and extra endpoint',n,deg,[(a.degree(),len(b)-1)for a,b in pts],inf.degree(),ep,flush=True)
  if n==7:
   assert not pts
   if reverse:assert inf.is_one()and ep
   else:assert inf==P.gen()and not ep
   inffield(W,h,K,g)
  else:
   assert inf.is_one()and not ep and len(pts)==1;y,b=pts[0]
   if n==12:gaussianfield(W,h,K,g,P,y,b,reverse)
   else:cfield(h,K,g,P,y,b,reverse,paths)
 print('all eight nonlinear residue factors excluded at 786433; the linear sixth tube is separate; no origin or negative-valuation inference',flush=True)
if __name__=='__main__':run('--literal'in sys.argv)
