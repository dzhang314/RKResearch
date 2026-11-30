"""Full physical fifth parent from literal trials and a rank-only determinant of three scalar quadrature reads."""
from overlap import *
from literal import L,early,integral
def data(fr,xx,cc,p,v,u,F,th):
 A=F(2+2*v);B=F(2-2*v if fr=='star' else 3+4*v);t=(A,B)[xx] if xx<2 else ((A,B)[cc]+F(u) if cc<2 else th);s=t if xx==2 else (t-u if cc==2 else th);y=t if xx==3 else (t-u if cc==3 else th);return t,[A,B,s,y]
def build(fr,xx,cc,p,v,u):
 F=fq_default_ctx(p,1);W=fq_default_poly_ctx(F);X=W.gen();n=6 if min(xx,cc)>=2 else 2;vs=[]
 for i in range(100):
  z=F(i);t,pe=data(fr,xx,cc,p,v,u,F,z);U=1+t
  if U.is_zero():continue
  q=early(F,W,v,fr,1/U,*pe)
  if q is None:continue
  vs.append((z,U**4*q[0]))
  if len(vs)==n+4:break
 assert len(vs)==n+4;P=L.ips(X,[x for x,y in vs[:n+1]],[y for x,y in vs[:n+1]]);assert P.degree()==n and all(P(x)==y for x,y in vs);h=nmod_poly(list(map(int,P.coeffs())),p);assert h==modrr(initial(fr,xx,cc)[0],p,v,u);return h
def check(fr,xx,cc,p,v,u,F,W,es,g):
 q,hs,h5=early(F,W,v,fr,g,*es);assert q.is_zero() and h5 is not None;hh=hs+[h5];i,j=[k for k in range(4) if k not in (xx,cc)];pe=[g*z for z in es]
 def mask(z,who=None):return L.prod(F(1),[z-t for k,t in enumerate(pe) if k!=who])
 assert all(integral(F,lambda x:x**j)==F(1)/(j+1) for j in range(8));M=[[integral(F,lambda x:x**(a+b)*mask(x)) for b in (2,1,0)] for a in (0,1)]
 M.append([integral(F,lambda x:x**b*(hh[i]*mask(x,i)-hh[j]*mask(x,j))) for b in (2,1,0)]);dd=L.det(F,M);assert not dd.is_zero();return dd
if __name__=='__main__':
 for p,v,u in ((5023,849,3020),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for w in (v,p-v):
    for x,c in itertools.permutations(range(4),2):
     if max(x,c)<2:continue
     h=build(fr,x,c,p,w,u);run(fr,x,c,p,w,u,h,check)
    print('all ten directed matched-endpoint fifth laws reconstructed from physical taps; all masked triple determinants nonzero',fr,p,w,u,flush=True)
