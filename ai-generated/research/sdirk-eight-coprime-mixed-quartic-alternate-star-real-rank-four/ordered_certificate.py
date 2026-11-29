"""Exact SOS reconstruction. The certificate uses fixed rational weights; no optimizer dependency."""
from real_rank import *
from math import lcm
sq=[((0,0,-3,1),16748584282983,2162308643125),((0,0,4,-4,1),3296154010929,21623086431250),((0,0,-6,1,1),6904603113158,10811543215625),((0,0,0,6,-5,1),15742789,609960125),((0,0,-6,0,1),890126043753,4324617286250),((0,0,0,-6,0,1),92466320348,2162308643125)]
def expr(q):
 s='0'
 for i,z in enumerate(q.coeffs()):
  v=int(z);assert z==v
  if not v:continue
  x='' if not i else '*x' if i==1 else '*x^'+str(i);s+=(' + ' if v>0 else ' - ')+str(abs(v))+x
 return s
def main():
 F,N,D,disc=core();M=lcm(*(b for z,a,b in sq));ws=[720*a*(M//b) for z,a,b in sq];cs=[Qq(list(z)) for z,a,b in sq]
 poly=M*disc+720*M+sum((w*c*c for w,c in zip(ws,cs)),Qq([]));h,rem=divmod(poly,F);assert not rem and 720*M>0 and all(w>0 for w in ws)
 name='SDIRK8CoprimeQuarticAlternateStarRealRank';ss=['import Init','','namespace RKCert.Portable.'+name,'variable {R : Type u} [Lean.Grind.CommRing R]','set_option maxHeartbeats 8000000','private def f (x : R) : R := '+expr(F),'private def n (x : R) : R := '+expr(N),'private def d (x : R) : R := '+expr(D),'private def disc (x : R) : R := -3*(d x)^2+36*(d x)*(n x)-72*(n x)^2','private def q (x : R) : R := '+expr(h)]
 for j,c in enumerate(cs):ss.append('private def h'+str(j)+' (x : R) : R := '+expr(c))
 lhs=f'{M}*disc x + {720*M}'+''.join(f' + {w}*(h{j} x)^2' for j,w in enumerate(ws))
 ss+=['private theorem originalSOS (x : R) :','    '+lhs+' = f x*q x := by','  unfold disc d n f q '+' '.join('h'+str(j) for j in range(len(ws))),'  grind only',
 'theorem equalHeadCubic (a b : R) :','    (6-18*a+9*a^2-a^3)-(6-18*b+9*b^2-b^3) =','      -(a-b)*((a+b)^2-a*b-9*(a+b)+18) := by grind only',
 'theorem clockDiscriminant (x a b : R) (hs : n x*(a+b)=d x)','    (hp : a*b=(a+b)^2-9*(a+b)+18) : disc x=(n x*(a-b))^2 := by',
 '  unfold disc','  rw [← hs]','  have h : (a-b)^2 = (a+b)^2-4*(a*b) := by grind only','  rw [hp] at h','  calc _ = (n x)^2*((a+b)^2-4*((a+b)^2-9*(a+b)+18)) := by grind only','       _ = (n x)^2*(a-b)^2 := by rw [← h]','       _ = _ := by grind only',
 'variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]',
 'theorem noOrderedLoss (x a b : R) (hf : f x=0) (hs : n x*(a+b)=d x)','    (hp : a*b=(a+b)^2-9*(a+b)+18) : False := by',
 '  have h := originalSOS x','  rw [hf, clockDiscriminant x a b hs hp] at h','  have hnorm : 0 ≤ (n x*(a-b))^2 := Lean.Grind.OrderedRing.sq_nonneg']
 for j in range(len(ws)):ss+=['  have z'+str(j)+' : 0 ≤ (h'+str(j)+' x)^2 := Lean.Grind.OrderedRing.sq_nonneg']
 ss+=['  grind only','#print axioms noOrderedLoss','end RKCert.Portable.'+name]
 out='\n'.join(ss)+'\n';p=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if os.environ.get('RK8_EMIT')=='1':p.write_text(out)
 else:assert p.read_text()==out
 print('exact positive SOS',M,ws,'quotient degree',h.degree(),flush=True)
if __name__=='__main__':main()
