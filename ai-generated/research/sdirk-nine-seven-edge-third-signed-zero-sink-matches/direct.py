"""Independent ordinary Volterra primitives and a five-individual-coordinate delta solve."""
from pathlib import Path
import sys
from fractions import Fraction as F
from flint import fmpz_mod_ctx as NC
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover'))
import field
def solve(a,b):
 n=len(a);w=[list(r)+[t]for r,t in zip(a,b)]
 for j in range(n):
  k=next(i for i in range(j,n)if w[i][j]!=0);w[j],w[k]=w[k],w[j];h=w[j][j];w[j]=[t/h for t in w[j]]
  for i in range(n):
   if i!=j:
    h=w[i][j];w[i]=[x-h*y for x,y in zip(w[i],w[j])]
 return [v[-1]for v in w]
def add(a,b):return [(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]
def sc(a,s):return [x*s for x in a]
def prod(a,b):
 v=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):v[i+j]+=x*y
 return v
def ev(p,z):return sum((v*z**i for i,v in enumerate(p)),z-z)
def fac(rows,e):
 v=[e]
 for h in rows:v=prod(v,[-h,e])
 return v
def go(q,u,cn,rev):
 one=cn(1);I=7*q;c=3*q;T=I+2;v=2-u
 # All model polynomials here are in X=h. The primitive is based at X=-1.
 def J(v):
  a=[cn(0)]+[t/cn(i+1)for i,t in enumerate(v)];a[0]=-ev(a,-one);return a
 def N(v):return add(J(v),sc(v,-one))
 def run(v,n):
  for _ in range(n):v=N(v)
  return v
 def M(j,v):return ev(J(run(v,j)),T-1)/T
 L3=run([one],3);L4=N(L3);P=prod([-c,one],L3);lam=M(7,[one]);Z=[cn(0),one]
 def syst(y):
  H=[v,u,y,I]if rev else [u,v,I,y];U=fac(H,one);w=M(4,U)/lam
  k0=add(U,sc(L3,-w))
  a,b=solve([[M(3,prod(f,vv))for vv in (P,L4)]for f in ([one],Z)],[-M(3,prod(f,k0))for f in ([one],Z)])
  k=add(add(k0,sc(P,a)),sc(L4,b));D=M(2,prod(Z,k));Y=M(2,prod(prod(Z,Z),k));S=[I*(Y-I*D),-Y,D]
  B=solve([[M(3,prod(f,vv))for vv in ([one],Z)]for f in (L4,P)],[M(2,prod(f,S))for f in (L4,P)])
  return ev(B,I),(H,U,w,S,B)
 left=cn(-3);right=cn(4);a=syst(left)[0];b=syst(right)[0];assert b!=a
 y=(left*b-right*a)/(b-a);v,(H,U,w,S,B)=syst(y);assert v==0 and ev(S,I)==0 and w!=0
 H=H+[c];F3=[cn(0)]*4+[ev(U,c)/w];assert F3[-1]!=0
 ps=[[cn(0)]*n+[one]for n in range(4)]
 rhs=[M(2,prod(S,f))-M(3,prod(B,f))for f in ps+[L3]]
 z=solve([[ev(f,h)for h in H]for f in ps]+[F3],rhs)
 assert all(sum((a*b for a,b in zip(row,z)),cn(0))==t for row,t in zip([[ev(f,h)for h in H]for f in ps]+[F3],rhs))
 j=H[:4].index(I);assert z[j]!=0;return y,z[j]
def runall():
 a=go(field.q,field.u,field.nf,False);assert go(field.q,field.u,field.nf,True)==a
 print('original K literal independent five-coordinate system in both true orderings: uniquely nonzero at second sink match')
 for n,q,u in ((233,85,86),(1009,277,440),(65537,3669,4081),(786433,744278,156437)):
  k=NC(n);a=go(k(q),k(u),k,False);assert go(k(q),k(u),k,True)==a;print(n,'reconstructed second mate and true second delta in both orderings',*map(int,a))
if __name__=='__main__':runall()
