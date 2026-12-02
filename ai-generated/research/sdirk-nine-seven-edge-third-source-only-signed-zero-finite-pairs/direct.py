"""Independent finite field sections via antiderivatives and direct part-by-part affine reads."""
from pathlib import Path
from math import prod
from flint import nmod_poly as P,fmpz_mod_ctx
from hashlib import sha256
import types,sys,json,subprocess
root=Path(__file__).resolve().parent;R=root.parent;old=R/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded';sys.path.insert(0,str(old))
import model as cm
def run(p,q,xs,archive):
 K=fmpz_mod_ctx(p);q=K(q);I=K(1);o=K(0);u,v=sorted(int(x)for x,e in P([-1,-2,1],p).roots());T=7*q+2;c=3*q;a=4*q;fac=cm.fac;mul=cm.mul
 def H(f):
  k=[o]+[v/K(i+1)for i,v in enumerate(f)];k[0]=-sum((v*(-I)**i for i,v in enumerate(k)),o);return k
 def N(f):
  k=H(f);return [v-(f[i]if i<len(f)else o)for i,v in enumerate(k)]
 def L(j):
  f=[I]
  for _ in range(j):f=N(f)
  return f
 def mu(j,f):
  for _ in range(j):f=N(f)
  return cm.ev(H(f),T-1)/T
 lam=mu(7,[I]);l3=L(3);l4=L(4);fix=mul([-c,I],l3);m0=mu(3,fix);m1=mu(3,[o]+fix)
 def entries(x,y):
  O=[K(u),K(v),x,y,c];U=fac(O[:4]);w=mu(4,U)/lam
  if w==o:raise ZeroDivisionError
  A=mu(3,U)-w*mu(3,l3);C=mu(3,[o]+U)-w*mu(3,[o]+l3)
  j=(a*A-C)/(m1-a*m0);b=(-A-j*m0)/lam
  k=[r+s+b*t for r,s,t in zip(U,mul([-w-j*c,j],l3),l4)]
  D=mu(2,[o]+k);Y=mu(2,[o,o]+k)
  def B(t):
   S=[t,-Y,D];r=mu(2,mul(S,l4))/lam;m=(mu(2,mul(S,fix))-m0*r)/(m1-a*m0);return [r-a*m,m]
  g=dict(old=O,D=D,Y=Y,L=L,m=mu,I=7*q,sc=w,B=B)
  fn=types.FunctionType(cm.gather.__code__,dict(cm.gather.__globals__,hull=lambda *_:(None,g)))
  E0=[o,o,I];E1=[I,o,I];E2=[o,I,I];coeff=[]
  for t in(o,I):
   r,_,_=fn(q,K(u),y,t,K,lambda z:I/z);s=[r(E)for E in(E0,E1,E2)]
   cc=[]
   for i,f in enumerate([y-c]*3+[I,w,I]):
    ds=[[s[0][i][j],s[1][i][j]-s[0][i][j],s[2][i][j]-s[0][i][j]]for j in(2,1)]
    cc.append([[aa/f,-bb/f]for aa,bb in zip(*ds)])
   coeff.append(cc)
  return [[[int(a)for a in z]for z in rr]+[[int(x-y)for x,y in zip(l,k)]for l,k in zip(ss,rr)]for rr,ss in zip(*coeff)]
 def inter(ss,ys):
  ans=P([],p);X=P([0,1],p)
  for i,k in enumerate(ys):
   f=P([1],p);d=1
   for j,v in enumerate(ss):
    if i!=j:f*=X-v;d=d*(ss[i]-v)%p
   ans+=f*(k*pow(d,-1,p)%p)
  return ans
 degrees=[]
 for x in xs:
  points=[];values=[]
  for yy in range(2,60):
   if yy in (u,v,x,int(c)):continue
   try:v0=entries(K(x),K(yy))
   except ZeroDivisionError:continue
   if x==xs[0]:
    for i,row in enumerate(archive["mat"]):
     for j,z in enumerate(row):
      for k,t in enumerate(z):assert int(P(t,p)(yy))==v0[i][j][k],(p,x,yy,i,j,k,int(P(t,p)(yy)),v0[i][j][k])
   points.append(yy);values.append(v0)
   if len(points)==14:break
  assert len(points)==14
  mats=[[[inter(points[:12],[v[i][j][k]for v in values[:12]])for k in range(2)]for j in range(6)]for i in range(6)]
  for loc,pt in enumerate(points[12:],12):assert all(int(f(pt))==values[loc][i][j][k]for i,r in enumerate(mats)for j,e in enumerate(r)for k,f in enumerate(e))
  de=[[max(f.degree()for e in mats[i][3*t:3*t+3]for f in e)for t in(0,1)]for i in (0,1,2,4,5)]
  assert de==[[2,1]]*5
  if x==xs[0]:assert [[[list(map(int,f))for f in e]for e in r]for r in mats]==archive['mat']
  degrees.append((x,len(points)))
 print('literal repeated-antiderivative sections, 72 signed coefficients at nominal match and all selected degrees at nonnominal x',p,degrees)
def main():
 js=json.loads((old/'projection.json').read_text())
 for tag in ('233','1009'):
  p=int(tag);q=js[tag]['q'];run(p,q,[2*q%p,2,7],js[tag])
 for name,script,reference in [('all true projective lines, two fifth orientations and signed minors',old/'direct.py',old/'direct-literal.txt'),('nonnominal strict prefix, ten literal four-site collision fixtures',R/'sdirk-nine-seven-edge-third-source-only-second-pair-curve/direct.py',R/'sdirk-nine-seven-edge-third-source-only-second-pair-curve/direct-literal.txt')]:
  out=subprocess.check_output([sys.executable,'-Bu',str(script)],cwd=script.parent);assert out==reference.read_bytes();print(name,sha256(out).hexdigest())
if __name__=='__main__':main()
