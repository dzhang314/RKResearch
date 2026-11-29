"""Additional fixed-grade control. The exponents here are already proved in whole_fifth.py, not inferred at this place."""
from whole_fifth import *
from residue_regular import pres
p=65519;pres(5,p,0);ns=sectors('fourth');gs=source_guards();sources=[]
for k,m,e in ((1,2,2),(13,2,12),(14,2,12),(15,2,12),(17,2,14),(18,2,12),(24,2,38),(25,7,147),(27,10,290)):
 if k==18:install(18)
 n=ns[k][0];root=-getcenter(k,n,gs)[0];sources.append((k,n,root,m,e))
extra=[(k,ns[k][0],e) for k,e in ((20,40),(21,12),(26,114),(28,428))]
h,rows=final(sources,extra,p);assert h.degree()==0;print('three-place full source-supported residual control',p,len(rows),flush=True)
