"""Independent physical-word evaluation: literal marked heads, ordinary-power nodal products and all 2-by-2 readings."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import permutations
from functools import lru_cache
D=Path(__file__).resolve().parent;src=SourceFileLoader('sourceScatterPencil',str(D.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def det(m):
 a,b,c=m;return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def literal(g,u,v,A,D):
 f=src.B.tail(g,u,False);q=src.B.tail(g,v,True);a,e=A;d,h=D
 # In these words I denotes an identity slot; group products back into a common grade.
 ff=[[(w+'N',z)for w,z in f],[(w+s,z*b)for w,z in f for s,b in [('C',e),('I',-a)]]]
 rr=[[('N'+w,z)for w,z in q],[(s+w,z*b)for w,z in q for s,b in [('C',-h),('I',h-d)]]]
 @lru_cache(None)
 def moment(s):return src.B.rawread(g,s)
 return [[[sum(a*b*moment(w+z+h)for w,a in fr for h,b in re)for fr in ff]for re in rr]for z in ['','C','N']]
def readings(b,k,t,A,red):
 def get(side):
  out=[]
  for j,l in [(0,0),(0,1),(1,0),(1,1)]:
   def alt(M):
    if side:return red(t[j][0]*M[l][1]-M[l][0]*t[j][1])
    return red(t[0][j]*M[1][l]-M[0][l]*t[1][j])
   n,d=alt(k),alt(b)
   if not n.is_zero()or not d.is_zero():out.append((n,d))
  return out
 rs=[(red(t[j][1]),red(A[1]*t[j][0]))for j in [0,1]];rs=[a for a in rs if any(not z.is_zero()for z in a)]
 return get(False),get(True),rs
def nodal(p,g,u,v,A,D,pivot,red):
 x4,x5,rho=pivot;one=g*0+1;sites=[(g*(1+u),one),(g*(1+2*u),one),A,x4,x5,(D[1]-D[0],D[1])]
 h=3*v-2;bb=1+2*v-v*v;k=4*v-bb*(2-v);T=[2*h*(1+v)-2*k,-2*h*(2+v)+4*k,2*h-k]
 inv=lambda i:pow(i%p,-1,p)
 def JminusTimes6(P):return [-6*P[0]]+[6*inv(i)*P[i-1]-6*(P[i]if i<len(P)else 0)for i in range(1,len(P)+1)]
 def hom(P,a,b):return sum(n*a**i*b**(len(P)-1-i)for i,n in enumerate(P))
 def attach(P,pair):
  x,h=pair;return [(h*P[j-1]if j else 0)-(x*P[j]if j<len(P)else 0)for j in range(1+len(P))]
 ft=[(1+u)*(1+2*u)*inv(2*u*u),(-2-3*u)*inv(2*u*u),inv(2*u*u)];eps=(6-2*ft[2])%p;Q=JminusTimes6(T);P6=JminusTimes6(ft)
 rear=src.B.tail(g,v,True)
 def tor(j,s):return sum(a*src.B.rawread(g,'C'*j+s+w)for w,a in rear)
 mom0=[tor(j,'')for j in range(6)];mom1=[tor(j,'N')for j in range(5)]
 rows=[]
 for i,(x,d)in enumerate(sites[:4]):
  P=[one]
  for j,a in enumerate(sites[:5]):
   if i!=j:P=attach(P,a)
  a6,b6=sites[5];ev=sum(a*t for a,t in zip(attach(P,sites[5]),mom0));ov=(x*b6-d*a6)*sum(a*t for a,t in zip(P,mom1));l=d-x;h0=g*d
  Dsix=6*k*(l-h0)-3*bb*T[1]*h0-2*T[2]*((bb-1)*h0+(bb+1)*l)
  left=6*bb*k*ov-Dsix*ev;right=6*hom(T,l,h0)*ov-hom(Q,l,h0)*ev;ph=hom(P6,x,h0)
  if i==3:
   a,e=A;r1,r0=rho;el=g*e;scale=el*r1
   ph=scale*ph-6*r0*(x*el-a*h0)*hom(ft,x,h0)
  else:scale=one
  rows.append([ph*left,eps*scale*h0*right,eps*scale*l*right])
 return [red(det(rows[:i]+rows[i+1:]))for i in range(4)]
def result(p,g,u,v,A,D,red=lambda x:x,custom=None):
 b,k,t=literal(g,u,v,A,D)if custom is None else custom
 f,r,z=readings(b,k,t,A,red)
 if not f or not r or not z:return None
 return nodal(p,g,u,v,A,D,(f[0],r[0],z[0]),red)
