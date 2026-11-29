"""Third split-place control on the already certified true fourth factors, with no additional inferred lift."""
from other_early import *
from residue_regular import pres
from sympy import sqrt_mod
def run(i,p):
 gs=source_guards();ns=sectors('fourth');gu[19]=('z','Wt');src=[]
 for k,m,e in ((1,2,2),(13,2,12),(14,2,12),(15,2,12),(17,2,14),(18,2,12),(19,2,16),(24,2,38),(25,7,147),(27,12,348)):
  n=ns[k][0]
  if k in (18,19):install(k)
  root=-getcenter(k,n,gs)[0];src.append((k,n,root,m,e))
 unc={}
 for k,e in ((20,40),(21,76),(22,64),(23,64),(26,114),(28,256 if i==4 else 556)):
  n=ns[k][0];E0=NF(n);hs,v=(None,None) if k!=23 else ([E0.mon(oldg(gs['z'],n))],[2]);unc[k]=(n,hs,v,e)
 for V in ([int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))] if i==2 else [0]):
  pres(i,p,V);h,rows=final_other(i,src,unc,p,V);print('independent full third-place closure with unsplit and split supports',i,p,V,h.degree(),len(rows),flush=True)
if __name__=='__main__':
 for ix in (4,2):run(ix,65519)
