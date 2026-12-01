from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,fmpq_poly as Q,fmpq as K
R=Path(__file__).resolve().parent;m=SourceFileLoader('rooted',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def main():
 X=Q([0,1]);hits=0
 for i in range(3,25):
  u=K(i);b=1+2*u-u*u;k=4*u-b*(2-u);s=3*u-2;t=2*u*s/k;cs=[1,1+u,1+2*u];ds=[1,b,1+4*u-4*u*u+2*u*t];T=Q([])
  for n in range(3):
   j,l=(n+1)%3,(n+2)%3;T+=ds[n]*(X-cs[j])*(X-cs[l])/((cs[n]-cs[j])*(cs[n]-cs[l]))
  L=(X-1)/b-T[1]/2-T[2]*(1+X+(X-1)/b)/3;N=T.integral()-T;h=T*L-N
  assert h==2*u**3*T[2]/(3*b*k)*(X-cs[0])*(X-cs[1])*(X-cs[2])
  for g in [2,3,5]:
   for a,d in [(2,7),(1,1),(0,3)]:
    M=m.coefficients(g,i,i,a,d,True);M2=m.coefficients(g,i,i,d,a,True);bm,cm,tm=M;br,cr,tr=M2
    assert all(bm[s][j]==br[j][s] and tm[s][j]==tr[j][s] and cm[s][j]+cr[j][s]==br[j][s]for s in range(2)for j in range(2))
    hits+=1
 print('22 independent rational first-ratio polynomial primitives and',hits,'literal rooted carrier matrix swaps; normalized cubic, T symmetry and adjoint clock complement verified')
if __name__=='__main__':main()
