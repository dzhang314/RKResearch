"""Independent ordinary four-site rank-one moment elimination and full physical tap/determinant regeneration."""
from sections import *
from uncal import mpol
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
old=R/'sdirk-eight-undetected-five-active-silent-fourth-eighth';sys.path.insert(0,str(old));spec=spec_from_file_location('raw_earlier_fifth',old/'direct.py');orig=module_from_spec(spec);spec.loader.exec_module(orig)
spec=spec_from_file_location('raw_current_ordinal',R/'sdirk-eight-undetected-five-active-ordinary-cubic-fifth-eighth/direct.py');actual=module_from_spec(spec);spec.loader.exec_module(actual)
def minors(known,o):
 c=mpol(known);p=known[0].context().modulus();m=[sum((a*pow(i+j+1,-1,p) for i,a in enumerate(c)),o) for j in range(4)];a,b,c,d=m;return a*c-b*b,a*d-b*c,b*d-c*c
@lru_cache(None)
def diag(p,re):
 C=nmod_mpoly_ctx.get(('g','s','y'),p);g,w,y=C.gens();t=1-g;dd=2*g-w if re=='star' else 2*w
 f,b,c=minors([g*y,t,t-w,t-dd],C.constant(0));F=f.resultant(b,1);G=f.resultant(c,1);h=F.gcd(G);gcount=0
 while True:
  z,e=divmod(h,g)
  if e:break
  h=z;gcount+=1
 # Obtain the squarefree common support of the complete bivariate resultants. The star pair may be exchanged.
 d=h.gcd(h.derivative(0)).gcd(h.derivative(2));sf,rr=divmod(h,d);assert not rr;sf=sf*pow(int(sf.leading_coefficient()),-1,p);print('independent universal raw ordinary rank-one Hankel support',p,re,'removed physical g power',gcount,'resultant degrees',F.degrees(),G.degrees(),'squarefree mask',sf.degrees(),flush=True);return sf
@lru_cache(None)
def head_recon(p,v,fr):
 K=fq_default_ctx(p,1);A,B,m,ha,hb=orig.phase(K,v,fr);grid=[list(range(5)),[j for j in range(1,16) if K(j) not in (A,B)][:4],list(range(5))];data=[orig.actual(K,K(g),K(s),K(y),v,fr)[0][:3] for g,s,y in itertools.product(*grid)];C,F,G=orig.fit(p,grid,data);W=fq_default_poly_ctx(K)
 for g,s,y in ((19,31,23),(43,97,17),(0,15,41)):
  vv=orig.actual(K,K(g),K(s),K(y),v,fr)[0][:3];assert [ev(f,(K(g),K(s),K(y)),K(0),p) for f in (C,F,G)]==list(vv)
 return C,F,G
def hardware(fr,re,p,v,ch,HM,AA,BB):
 assert diag(p,re)==HM*pow(int(HM.leading_coefficient()),-1,p);C,F,G=head_recon(p,v,fr);assert [C,F,G]==ch[:3];K=fq_default_ctx(p,1);A,B,m,ha,hb=orig.phase(K,v,fr)
 if fr=='star':
  grid=[list(range(5)),[0],[k for k in range(2,22) if K(2*k+1)/3 not in (A,B)][:7]];aa,=orig.fit(p,grid,[[orig.actual(K,K(g),K(2*y+1)/3,K(y),v,fr)[0][1]] for g,s,y in itertools.product(*grid)]);bb=aa
 else:
  hr=O.un(ch[11],2);hy=ch[11]*pow(int(hr.leading_coefficient()),-1,p);aa,ra=divmod(C.resultant(F,1),hy**2);bb,rb=divmod(C.resultant(G,1),hy**2);assert not ra and not rb
 assert aa==AA and bb==BB
def node(E,Y,fr,re,p,v,g,y,z):
 w=Y.gen();tail=1-g;d=2*g-w if re=='star' else 2*w;co=mpol([g*y+0*w,tail+w*0,tail-w,tail-d]);M=[sum((q/(j+i+1) for i,q in enumerate(co)),Y.zero()) for j in range(4)];a,b,c,d=M;u=(a*c-b*b).gcd(a*d-b*c).gcd(b*d-c*c);assert u.degree()==(2 if re=='star' else 1) and u.gcd(a).degree()==0 and ((b-g*z*a)%u).is_zero()
if __name__=='__main__':
 for p,vs in CONTROL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   finite(fr,re,p,v,independent={'node':node,'stage':actual.literal},hardware=hardware)
