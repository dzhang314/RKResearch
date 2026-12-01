"""Complete integral gamma projections for each omitted-root vertical curve, plus full residue companions."""
from source import *
from flint import nmod_poly as F
from hashlib import sha256
import json
def ar(w):return list(map(int,w))
def digest(a):return sha256(repr(a).encode()).hexdigest()
def bezout(source,rr,p):
 for e in range(1,source.degree()+2):
  w=sum((e**i*t for i,t in enumerate(rr[1:])),F([],p))%source
  if w.gcd(source).is_one():return e,w
 raise AssertionError('no separating combination')
def run():
 hs=inputs();ret=[]
 # The three original pairwise projected cofactors have a common polynomial divisor,
 # not necessarily all their common closed points. Verify its actual exact factorization.
 z=[inner(hs[0],f)for f in hs[1:4]];G=reduce(lambda x,y:x.gcd(y),z);fac=G.factor()[1]
 assert G.degrees()==(235,60)and sorted((w.degrees(),i)for w,i in fac)==[((1,0),44),((3,3),1),((3,3),2),((3,3),3),((173,42),1)]
 print('Original rank resultants:',[v.degrees()for v in z],'; common divisor (235,60) has one (173,42) factor plus the three vertical cubics and gamma^44')
 for c in range(3):
  C,H,g4=vertical(c,hs);mult=next(e for w,e in fac if w==C or w==-C);a=inner(H[0],H[1]);b=outer(C,a);o=next(i for i,t in enumerate(b)if t);n=b.degree();assert (n,o)==[(1154,125),(1164,128),(1210,118)][c];bn=Z(ar(b)[o:])
  row={'c':c,'C':[[i,j,int(v)]for(i,j),v in sorted(C.to_dict().items())],'mult':mult,'degree':n,'ord':o,'inner':list(a.degrees()),'gamma_sha256':digest(ar(b)),'places':[]}
  print('c',c,'vertical multiplicity',mult,'exact inner',a.degrees(),'outer bound',3*a.degrees()[0]+3*a.degrees()[1],'actual degree/order',n,o,'digest',row['gamma_sha256'],flush=True)
  for p in (1009,2011):
   f0=F(ar(bn),p);assert f0.degree()==n-o and f0[0];hq=[fi(p,w)for w in H+[g4]];cq=fi(p,C);rr=[];inn=[]
   for h in hq[1:]:
    r=hq[0].resultant(h,2);d=r.degrees();s=cq.resultant(r,1);k=s.to_dict();rr.append(F([int(k.get((i,0,0),0))for i in range(s.degrees()[0]+1)],p));inn.append(list(d[:2]))
   assert inn[0]==list(a.degrees()) and rr[0].degree()==n
   x=F([0,1],p);same=rr[0]//x**o;assert same*x**o==rr[0] and same*f0.leading_coefficient()==f0*same.leading_coefficient()
   assert reduce(lambda a,b:a.gcd(b),[f0,*rr[1:]]).is_one()
   ell,w=bezout(f0,rr,p);row['places'].append({'p':p,'inners':inn,'rr':[ar(v)for v in rr],'source':ar(f0),'ell':ell,'sep':ar(w)})
   print('  p',p,'complete inner and outer degrees',inn,[v.degree()for v in rr],'; strict lc/constant',int(f0.leading_coefficient()),int(f0[0]),'; Bezout unit, ell',ell)
  ret.append(row)
 ctl=D/'controls.json'
 if '--emit'in sys.argv:ctl.write_text(json.dumps(ret,default=int,separators=(',',':'))+'\n')
 else:assert json.loads(ctl.read_text())==ret
if __name__=='__main__':run()
