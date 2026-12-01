"""Positive isolated calibration controls and independent 200-tree positive/negative fixtures."""
from enumerator import *
from math import factorial
from fractions import Fraction as F
def repeated():
 K=Field([0,1]);q=K;pref=list(map(q,[0,1,2,3]));zz=list(map(q,[1,2,5,11]));a=q(5);zA,zB=q(7),q(-2)
 # Derive g directly by cardinal interpolation at six *labelled* nodes; repeat() never sees these labels.
 xs=pref+[a,a];zs=zz+[zA,zB];m=monoms(3);mom=[row(m,x,z)for x,z in zip(xs,zs)]
 w,_=solve(K,mom,list(map(q,[0,0,0,0,1,1])),6,'synthetic six labelled points',True)
 # A raw first-four solve using the normalised zero-trace primitive correction at each known input.
 m2=monoms(2);mat=[[h*t for t in row(m2,x,h)]for x,h in zip(pref,zz)];r,_=solve(K,mat,[-prim(K,m,w,x)for x in pref],4,'synthetic four labelled points',True)
 image=lambda z:prim(K,m,w,a)+z*dot(K,row(m2,a,z),r);h=[zA*zB,-zA-zB,q(1)]
 for x,y in[(zA,zB),(zB,zA)]:
  g=image(x);feed=image(y)-g;assert feed and repeat(K,g,pref,zz,a,h)==[x,y];print('double middle physical linear labelling fixture',x,y,'diagonal',g,'consecutive feed',feed)
 # Clock collision with a known outer pair removes only the matching actual z factor.
 assert remove(K,h,zA)==[-zB,q(1)]and remove(K,h,q(0))==h
def euler():
 K=Field([0,1]);z=K(0);A=[];b=[]
 for n in range(1,9):
  a=K(str(F((-1)**(8-n)*n**7,factorial(n-1)*factorial(8-n))));off=len(A)
  for j in range(n):
   A.append([K(1)/n if off<=i<off+j else z for i in range(36)]);b.append(a/n)
 counts=rooted(K,A,b);print('positive order-eight Euler-extrapolation control:',counts,'total',sum(counts),'distinct rooted conditions')
 b[0]+=1
 try:rooted(K,A,b)
 except Reject as err:assert str(err)=='ordinary rooted tree 1:0';print('independent deliberately broken weight rejected at',str(err))
 else:raise AssertionError
def rejected():
 K=Field([-2,0,1]);s=K([0,1]);assert s*s==2 and s/(3+s)*(3+s)==s and (1/s)*s==1
 for g,u,v,expect in[(1/s,s,s+1,'forbidden opening guard'),(s/3,3+s,4+s,'clock Segre')]:
  try:recover(K,g,u,v)
  except Reject as err:assert str(err)==expect;print('genuine quadratic-field constructor control:',err)
  else:raise AssertionError
def residues():
 from flint import fq_default_ctx
 K=fq_default_ctx(1009,1);a=json.loads((R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/controls.json').read_text())['data'][0]
 meds=[]
 for x in a['parts']:
  if len(x['f'])!=2:continue
  u=K(-x['f'][0])/x['f'][1];v=K(x['v'][0])
  try:recover(K,K(3),u,v)
  except Reject as e:assert str(e)=='even Legendre fourth';meds.append((int(u),int(v)))
  else:raise AssertionError
 assert len(meds)==4;print('four pre-existing complete Segre intersections pass both calibrations and fail the actual fourth:',meds)
if __name__=='__main__':repeated();euler();rejected();residues()
