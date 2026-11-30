"""Original true amplitude on either nonzero physical fifth calibration, even if the other chart is zero."""
from markbase import *
@lru_cache(None)
def profile(fr):
 rd,qu,hs,A,B,L,q,ll,lq,Q,za,zt,ea,et,zg,N=basis(fr);phi=X**3-4*X**2-X+2;rf=lambda h:rd(h%phi);k=1+2*X-X*X;mu=t0-X
 def at(h,j):return rd(sub(h,0,j))
 T=t0;C=mu;mG=[]
 for row in zg:
  a,b=row[1],-row[0]
  su=lambda x:rd(a*at(L,x)+b*at(q,x));tu=lambda x:rd(a*at(ll,x)+b*at(lq,x))
  pu=rf(2*su(C)*tu(T)-k*su(T)*tu(C));gg=syl(Q,pu,rf,coef,1);assert pu.degrees()[:4]==(2,6,2,28) and gg.degrees()[:4]==(2,0,2,80);print('true normalized fifth-chart gap and original Q/gap fixed-Y Sylvester',fr,pu.degrees()[:4],gg.degrees()[:4],flush=True);mG.append((pu,gg))
 return mG
@lru_cache(None)
def project(fr):
 rd,qu,hs,*_=basis(fr);phi=X**3-4*X**2-X+2;rr=lambda z:red(z%phi)
 def norm_s(q):return q**3 if q.degrees()[2]<=0 else syl(hs,q,rr,coef,2)
 out=[norm_s(z) for p,z in profile(fr)];print('true v/u-field terminal projections after the whole marked fourth cubic',fr,[z.degrees() for z in out],flush=True)
 return out
if __name__=='__main__':
 for fr in ('star','arithmetic'):project(fr)
