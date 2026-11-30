import os
from prime import *
from exactplaces import original
from height import height
from affine_receipts import finish
def run():
 fs,(t19,a9,cross),rs,ex=data();original()
 F=height(fs,0,4);K=old.KQ;x=old.GQ;A9=K.from_dict({(u,g):v for (g,s,u),v in a9.to_dict().items()});Q4=old.monic(1400*x**4-840*x**3+180*x*x-20*x+1);P=K.from_dict({(u,g):int(c) for u,p in enumerate(F) for g,c in enumerate(p.coeffs())})
 assert P.degrees()==(2,599);D=old.mul(x**50,old.mul(old.mpow(Q4,8),old.mpow(A9,2)));q=old.mm(P,D);assert q is not None and q.degrees()==(2,499);print('original height exact division: gamma^50 times zero-slope-quartic^8 times A9^2; free quotient degree 499',flush=True)
 for p,v,u in places:
  labels=(t19,a9,cross);cs=[spec(a,p,u) for a in fs];rows=[[spec(a,p,u) for a in row] for row in rs];h=units(spec(xc(P),p,u),p);assert mon(h)==mon(units(cs[0].resultant(cs[4],1),p));heightset(p,u,cs,labels,xc(q));local(p,v,u,rows,cs,labels,ex)
 finish(False,os.environ.get('RK8_EMIT')=='1')
if __name__=='__main__':run()
