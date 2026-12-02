from sympy.polys.domains import QQ
from sympy.polys.rings import ring
from sympy import Poly as SP,Symbol
from math import factorial,comb
import json,sys
from pathlib import Path
d0=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
from functools import lru_cache
@lru_cache(None)
def para(printed=True):
 X0=Symbol('g');K=QQ.alg_field_from_poly(SP.from_list(d0[::-1],X0),alias='g');R,w,P=ring('w,P',K);q=R(K.unit);c=3*q
 U=16+4*w*P;V=(4-w)*P-4*(w*w-6*w+4);s=6-w
 p2=1+2*c-c*c;X=U-p2*V;psi=c*c-s*c+P;k=(c-4)*U+4*c*V
 mu=lambda n,i:sum((QQ(factorial(h),factorial(j+h+1))*comb(n,j)*comb(i,h)*(-1)**(n-j+i-h)*(2+7*q)**(j+h)for j in range(n+1)for h in range(i+1)),R.zero)
 m=[mu(4,j)for j in range(5)];v=[m[i+2]-2*m[i+1]-m[i]for i in range(3)];M=v[2]-s*v[1]+P*v[0];la=mu(7,0)
 C3=c**3-6*c*c+3*c+4;LL4=c**4-12*c**3+30*c*c+4*c-15;L=6*U*la*psi-k*M;A=6*p2*la*psi+C3*M;Y=(15-10*c+c*c)*U+4*c*(c-6)*V-144*p2
 assert U*A==p2*L-4*c*X*M
 raw=144*U*A*A+Y*A*L+LL4*L*L;f,r=raw.div(psi*X);assert r==0
 ff=f.monic();assert ff.degree(w)==3 and ff.degree(P)==1
 coeff=lambda a,k:R.from_dict({(i,0):v for (i,j),v in a.to_dict().items()if j==k})
 g=coeff(ff,1);b=coeff(ff,0);sc=R.one
 assert g.degree(w)==2 and b.degree(w)==3 and g.gcd(b)==sc
 if printed:print('raw (w,P) degrees',raw.degree(w),raw.degree(P),'true paid factors Ψ and ξ numerator',psi.degree(w),X.degree(w),'original residual bidegrees',ff.degree(w),ff.degree(P),'P numerator/denom degrees',b.degree(w),g.degree(w),'gcd over Q(q)[w] one')
 return K,R,w,P,q,-b,g
def cp(a):
 a0=a.to_dict()
 return [[str(v)for v in reversed(a0[(j,0)].rep)]if(j,0)in a0 else []for j in range(a.degree()+1)]
def table():
 K,R,w,P,q,f,g=para();return dict(D=d0,product_num=cp(f),product_den=cp(g))
if __name__=='__main__':
 v=json.dumps(table(),sort_keys=True,separators=(',',':'))+'\n';dest=Path(__file__).with_name('parameter.json')
 if '--emit'in sys.argv:dest.write_text(v)
 else:assert dest.read_text()==v
