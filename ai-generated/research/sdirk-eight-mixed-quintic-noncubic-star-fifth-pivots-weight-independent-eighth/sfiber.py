from slices import *
from local import cc,smode,ko,hgcd,mon,pd,mul,QP
import json,os
def comp(ii,ff):
 fs,rs,cs,g,o=prep();h=QP(ff);cut=cc(cs[ii],h,3);assert cut;G=mon(cut,h);D=G[:];rem=[]
 for nm,z in g:
  if z.degrees()[0]>0:continue
  gd=cc(z,h,3)
  if not gd:print('actual zero scalar guard',nm,flush=True);return [QP([1])],G
  gg=hgcd(D,gd,h);dd,ro=pd(D,gg,h);assert not ro and mul(dd,gg,h)==D
  if len(gg)>1:rem.append((nm,len(gg)-1))
  D=dd
 print('physical cut over Q(t)',ii,h.degree(),int(h[h.degree()]),len(G)-1,'removed',rem,'remaining',len(D)-1,flush=True);return D,G
