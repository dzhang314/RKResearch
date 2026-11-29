"""Direct original weighted order, not a lift from the observed modular second point."""
from rank_tangent import *
def go(i):
 n=sectors('fourth')[24][0];gs=source_guards();loc=Local(n,-getcenter(24,n,gs)[0]);tt=Tangent(loc,gs['Tt']);t=time.monotonic();K=placement(i)[-1];mv=tt.val(K,4)
 print('direct proper sixth plane original weighted multiplicity at rank-loss tangent',i,24,mv,'seconds',round(time.monotonic()-t,2),flush=True);return mv
if __name__=='__main__':go(int(os.environ.get('RK8_SITE','5')))
