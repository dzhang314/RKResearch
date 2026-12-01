from pathlib import Path
import sys
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'))
import algebra as m
from flint import fmpz_mpoly_ctx as ZZ
def plus(p,q):return [x+y for x,y in zip(p,q)]
def times(p,s):return [x*s for x in p]
def cq(g,s,rev):
 k=4*s-(1+2*s-s*s)*(2-s);beta=1+2*s-s*s;third=k*(1+4*s-4*s*s)+4*s*s*(3*s-2);A=k*beta*third
 df=[A,A*beta,beta*third**2];nodes=[g,g*(1+s),g*(1+2*s)];leg=lambda x:70*x**4-140*x**3+90*x**2-20*x+1
 pf=[A*leg(nodes[0]),k*third*leg(nodes[1]),k*k*beta*leg(nodes[2])]
 def quad(val):
  v,w,x=val;q=4*w-3*v-x;r=x-2*w+v;a=(1-g if rev else -g);b=(-1 if rev else 1);h=g*s
  return [2*v*h*h+q*h*a+r*a*a,q*h*b+2*r*a*b,r*b*b]
 return quad(pf),quad(df),2*(g*s)**2*A
def cical(g,u,v):
 pf,df,hf=cq(g,u,False);pr,dr,hr=cq(g,v,True)
 M=list(zip(pr,times(pf,-1),df,times(dr,-1)));co=[(-1)**j*m.det([r[:j]+r[j+1:]for r in M])for j in range(4)]
 return hr**2*co[0]*co[3]-hf**2*co[1]*co[2],co,(hf,hr)

def original():
 C=ZZ.get(('g','u','v'));g,u,v=C.gens();G,co,e=cical(g,u,v);assert G.degrees()==(22,48,48)
 def guard(s):
  b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2
  assert k*(1+4*s-4*s*s)+4*s*s*(3*s-2)==-b*j
  return s**8*b**6*k**2*j**2
 h=1024*(u-v)*g**6*guard(u)*guard(v);F,r=divmod(G,h);assert r.is_zero() and G==h*F and F.content()==1 and F.degrees()==(16,15,15)
 assert C.from_dict({(i,k,j):a for(i,j,k),a in F.to_dict().items()})==F
 return F
