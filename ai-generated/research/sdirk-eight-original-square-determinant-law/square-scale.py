"""Check both local normalization conventions at all reduced roots without
assuming equal signed input weights. D2 is twice the archived defect."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys,os
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-fifth-site-native'))
from factor import m
def check(u,p):
 rows=[];old=m.cramer;nums=[]
 def intercept(M,B):
  r=old(M,B);rows.append(r);return r
 m.cramer=intercept
 try:
  with redirect_stdout(StringIO()):v,a,x,y=m.phase(u,p,lambda q,*_:nums.extend(q))
 finally:m.cramer=old
 F=m.Fr;g=F([0,1]);D=m.D;t=g*v;beta=1+2*v-v*v;k=4*v-beta*(2-v);s=3*v-2;adj=m.solve(k,2*t*s)
 c=[g,g+t,g+2*t,a,x];N=[[],[t],[2*t-adj,adj],rows[0][1],rows[1][1]]
 ref=m.grade(g,v,c,N);raw=[ref[3](s)for s in ([F(1)]*5,c,ref[1](c),ref[0](ref[0]([F(1)]*5)))]
 base=m.determinant(list(map(list,zip(*(raw+[[z*z for z in ref[4]]])))));assert base.n==nums[19] and base.d.gcd(D)==1
 def eq(z,y):
  z,y=map(F,(z,y));assert z.d.gcd(D)==y.d.gcd(D)==1 and (z.n*y.d-z.d*y.n)%D==0
 for zz in ((1,1,1,1,1),(2,3,5,7,11)):
  z=list(map(F,zz))
  P=[[m.solve(z[j],N[i][j]*z[i])for j in range(i)]for i in range(5)]
  def strict(w):return [sum((p*y for p,y in zip(row,w)),F(0))for row in P]
  def full(w):return [s+g*y for s,y in zip(strict(w),w)]
  def clk(w):return [a*b for a,b in zip(c,w)]
  def comm(w):return [a-b-h for a,b,h in zip(clk(full(w)),full(clk(w)),full(full(w)))]
  inputs=[z,clk(z),clk(clk(z)),strict(strict(z))]
  cs=[[m.solve(zi,y)for zi,y in zip(z,comm(w))]for w in inputs];d2=[m.solve(zi,2*a-b)**2 for zi,a,b in zip(z,full(clk(z)),clk(clk(z)))]
  for i in range(5):
   for j in range(4):eq(cs[j][i],raw[j][i])
   eq(d2[i],4*ref[4][i]**2)
  actual=m.determinant(list(map(list,zip(*(cs+[d2])))));eq(actual,4*base)
 print('phase',u,'prime',p,'all twenty literal commutator coordinates, normalized squared D2 and factor-4 ordinal-19 determinant agree in the unit-weight and nonconstant signed normalizations')
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):check(u,p)
