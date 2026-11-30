from eliminate import *
from saturation import original as star_saturation
def div_product(f,B):
 v=f*K(B.a,-B.b);w=B.norm();wp=w.numer();co=wp.content();W=wp//co
 def split(c):
  a=c.numer();q=a//W;assert q*W==a;return QP(q)*(w.denom())/(c.denom()*co)
 z=K(split(v.a),split(v.b));assert f==B*z;return z
def sat():
 f=original();T,F,hs,pars=get();q0,q1=hs[:2];g=X;x=1-g;p0=g*q0;U=sum(([1,-20,90,-140,70][i]*(-p0)**i*q1**(4-i) for i in range(5)),K(0));V=p0+q1*x;rstar,h44,c24=star_saturation();assert h44*c24==U
 B=prim(g**19*U**3*V**2*h44**5);r=div_product(f,B);assert r.deg()==335 and f==r*B;print('complete symmetric arithmetic true field saturation',f.deg(),r.deg(),h44.deg(),c24.deg(),flush=True);return f,r,h44
if __name__=='__main__':sat()
