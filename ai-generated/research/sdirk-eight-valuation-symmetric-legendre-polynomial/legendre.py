"""Exact arithmetic only: the cleared Legendre cofactor in the native orientation."""
import hashlib,os,re,sys
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from flint import fmpz_mpoly_ctx
old=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
C=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=C.gens()
T=fmpz_mpoly_ctx.get(('g','sigma','pi'));G,S,P=T.gens()
def native(g,x,rv):
 b=1+2*x-x*x; k=4*x-b*(2-x); j=4*x**3-12*x*x+3*x+2; n=-b*j; c=k*b*n;h=g*x
 def gauss(z):return 1-20*z+90*z*z-140*z**3+70*z**4
 def quad(vals):
  z,w,t=vals;q=4*w-3*z-t;r=t-2*w+z; a,B=(1-g,-1)if rv else(-g,1)
  return [2*z*h*h+q*h*a+r*a*a,q*h*B+2*r*a*B,r*B*B]
 return quad([x*gauss(g+i*h)for i,x in enumerate([c,k*n,k*k*b])]),quad([c,c*b,b*n*n]),2*h*h*c
def cofactor(g,u,v):
 pf,df,f=native(g,u,False);pr,dr,r=native(g,v,True)
 A=[[pr[i],-pf[i],df[i],-dr[i]]for i in range(3)]
 def det(i,j,k):
  a,b,c=A
  return a[i]*(b[j]*c[k]-c[j]*b[k])-a[j]*(b[i]*c[k]-c[i]*b[k])+a[k]*(b[i]*c[j]-b[j]*c[i])
 # Segre.minor0,...,3: omit columns xx,xz,zx,zz respectively.
 return r*r*det(1,2,0)*(-det(3,1,2))-f*f*(-det(3,2,0))*det(3,1,0)
def guard(x):return x**8*(1+2*x-x*x)**6*(4*x-(1+2*x-x*x)*(2-x))**2*(4*x**3-12*x*x+3*x+2)**2
def dict_(p):return {tuple(map(int,k)):int(a)for k,a in p.to_dict().items()}
def digest(p):return hashlib.sha256(repr(sorted(dict_(p).items())).encode()).hexdigest()
def symmetric(a):
 ds=dict_(a);assert all(ds.get((i,k,j))==z for (i,j,k),z in ds.items());p=[T.constant(2),S]
 for j in range(2,16):p.append(S*p[-1]-P*p[-2])
 return sum((z*G**i*P**k*(p[j-k]if j>k else 1)for(i,j,k),z in ds.items()if j>=k),T.constant(0))
def verify():
 d=old/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'
 sys.path.insert(0,str(d));import quartic
 h=cofactor(g,u,v);original,cq,(ef,er)=quartic.cical(g,u,v)
 assert native(g,u,False)==quartic.cq(g,u,False)and native(g,v,True)==quartic.cq(g,v,True)
 assert original==h and h.degrees()==(22,48,48)
 den=1024*g**6*(u-v)*guard(u)*guard(v)
 unsym,rem=divmod(h,den);assert not rem and h==den*unsym and unsym.content()==1
 assert unsym==quartic.original() and len(dict_(unsym))==4199
 spec=spec_from_file_location('legendre_independent',d/'direct.py')
 direct=module_from_spec(spec);spec.loader.exec_module(direct)
 assert dict_(unsym)==direct.literal()
 tensor=symmetric(unsym); td=dict_(tensor)
 assert max(j+k for i,j,k in td)==15 and tensor.degrees()==(16,15,14)
 back=sum((a*g**i*(u+v)**j*(u*v)**k for (i,j,k),a in td.items()),C.constant(0))
 assert back==unsym
 sys.path.insert(0,str(old/'sdirk-eight-width-ten-no-small-degree-eight-diagonal'))
 import inputs
 assert dict_(inputs.SS.symmetric(inputs.q.original()))==td
 trace=(old/'sdirk-eight-width-ten-six-projective-residue-obstructions/full-exact.txt').read_text()
 assert re.search(r'^primitive original inputs [a-f0-9]{64} '+digest(tensor)+' ',trace,re.M)
 print('All twelve cleared coefficient rows, two end masses and raw cofactor agree with the original interpolation. No rank or minor division.')
 print('H = 1024 g^6 (u-v) D(u)D(v) G(g,u+v,uv), verified in Z[g,u,v]. D(x)=x^8 beta(x)^6 k(x)^2 j(x)^2.')
 print('Independent original-clock Lagrange method agrees on all',len(dict_(unsym)),'unshifted coefficients; primitive degrees',unsym.degrees())
 print('Historical second valuation input matches on all',len(td),'symmetric coefficients; degrees',tensor.degrees(),'; total sigma/pi degree 15; sha256',digest(tensor))
 print('This is an integral polynomial identity only. No specialization at u=v, beta=0, k=0 or j=0 has been cancelled.')
 return tensor
if __name__=='__main__':verify()
