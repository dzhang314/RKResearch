"""Independent tau contraction, primitive seven-row moment interpolation, and literal fifth split Gram."""
from pathlib import Path
from itertools import combinations
from functools import reduce
import importlib.util,json
from flint import nmod_poly as P,fq_default_ctx as FC,fmpz_mod_poly_ctx as PC,fq_default_poly_ctx as QC
here=Path(__file__).resolve().parent;src=here.parent/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded'/'direct.py'
sp=importlib.util.spec_from_file_location('literal_other_orientation',src);prev=importlib.util.module_from_spec(sp);sp.loader.exec_module(prev)
L=prev.L;det=L.det;ev=L.ev;mul=L.mul;elim=L.elim
def model(p,q,K,z):
 m=L.Model(K,p,q);m.old=lambda _: [m.u,m.v,m.I,z,3*m.q];o=m.old(z);c=o[-1];e=m.one;t=m.zero;U=L.fac(o[:4]);r4=m.card(4,o);Fc=m.mm[7][0]/r4[4];w=ev(U,c)/Fc
 b=m.L[3];h=mul([-c,e],b);j,k=elim([[m.mu(3,[t]*a+h),m.mu(3,[t]*a+m.L[4])]for a in (0,1)],[w*m.mu(3,[t]*a+b)-m.mu(3,[t]*a+U)for a in (0,1)]);A=[x+y+v*k for x,y,v in zip(U,mul([-w-j*c,j],b),m.L[4])]
 D,Y=[m.mu(2,[t]*a+A)for a in (1,2)]
 def SB(tau):
  S=[tau,-Y,D];f=[m.L[4],h];B=elim([[m.mu(3,v),m.mu(3,[t]+v)]for v in f],[m.mu(2,mul(S,v))for v in f]);return S,B
 return m,o,r4,Fc,D,Y,SB
def seven(m,o,Fc,r,s,tau,D,Y):
 e,t=m.one,m.zero;c=o[-1];hs=o+[r,s];assert len(set(map(str,hs)))==7
 F=[t]*4+[Fc];mat=[[h**j for h in hs]+[t,t]for j in range(6)]+[[a*h**j for a,h in zip(F,o)]+[t,t,r**j,s**j]for j in range(3)]
 vals=elim(mat,m.mm[3][:6]+[m.mu(3,[t]*j+m.L[3])for j in range(3)]);w=vals[:7];assert w[-1]!=t and w[-2]!=t;F+= [vals[7]/w[-2],vals[8]/w[-1]]
 f4=elim([[w[-2],w[-1]],[r*w[-2],s*w[-1]]],[m.mu(3,m.L[4]),m.mu(3,[t]+m.L[4])]);cols=[[h**j for h in hs]for j in range(4)]+[F,[a*h for a,h in zip(F,hs)],[t]*5+f4]
 S=[tau,-Y,D];mods=[[t]*j+[e]for j in range(4)]+[m.L[3],[t]+m.L[3],m.L[4]];W=elim(cols,[m.mu(2,mul(S,f))for f in mods])
 return hs,w,F,W
def tensor_control(p,q,Q):
 K=FC(p,1,fq_type='FQ_NMOD');pts=0;dirs=0
 for k in range(1,100):
  z=K(k)
  try:m,o,r4,Fc,D,Y,SB=model(p,q,K,z)
  except (AssertionError,ValueError,ZeroDivisionError):continue
  if len(set(map(str,o)))!=5:continue
  t,e=m.zero,m.one;c=o[-1];uc=ev(L.fac(o[:4]),c);Ebank=[];cand=[]
  for i,j in combinations(range(2,14),2):
   r,s=K(i),K(j)
   if r in o or s in o:continue
   E=[r*s,-r-s,e];eb=[e,E[0],E[1]]
   if elim(Ebank+[eb])!=len(Ebank)+1:continue
   shots=[]
   try:
    for tv in (-2,3):
     tau=K(tv);S=SB(tau)[0];hs,w,F,W=seven(m,o,Fc,r,s,tau,D,Y);raw=[]
     for h,f3,a,b in zip(hs,F,w,W):
      l=m.I-h;lll=ev(m.L[2],l);raw.append([4*(f3-ev(m.L[3],h))*b,-((2*l-(l-4)*lll)*b+3*lll*ev(S,h)*a)])
     out=[]
     for a,h in enumerate(o):
      scale=uc*ev(L.fac(o[:a]+o[a+1:4]),h)if a<4 else uc
      if a<3:scale/=z-c
      out.append([ev(E,h)*scale*x for x in raw[a]])
     out.append([sum(h*(m.I-h)*v[b]for h,v in zip(hs,raw))for b in range(2)])
     shots.append(out)
   except (AssertionError,ValueError,ZeroDivisionError):continue
   for tt,rr in zip((-2,3),shots):
    for n,data in enumerate(Q['mat']):
     for b in range(2):
      a=[K(int(P(v[b],p)(k)))for v in data];pred=sum((a[h]+tt*a[3+h])*eb[h]for h in range(3));assert pred==rr[n][b],(p,k,i,j,tt,n,b)
   Ebank.append(eb);dirs+=2
   if len(Ebank)==3:break
  if len(Ebank)==3:pts+=1
  if pts==8:break
 assert pts==8 and dirs>=48;print(p,'all 72 original matrix sections reconstructed from seven signed individual masses at 8 mate values × 3 independent fourth quadratics × 2 fifth constants, including the unclipped matched row and whole marked sum')
def quart(p,q,K,z,t):
 m,o,r4,Fc,D,Y,SB=model(p,q,K,z);e,z0=m.one,m.zero;pi,s,tau=[K(t[h])for h in ('v','s','tau')];E=[pi,-s,e];S,B=SB(tau);f3=[z0]*4+[Fc];fs=[[z0]*j+[e]for j in range(4)]+[m.L[3]];A=[[h**j for h in o]for j in range(4)]+[f3]
 a=elim(A,[m.mu(3,mul(E,f))for f in fs]);d=elim(A,[m.mu(2,mul(S,f))-m.mu(3,mul(B,f))for f in fs]);r=[];uc=ev(L.fac(o[:4]),o[4])
 for j,h in enumerate(o):
  l=m.I-h;lh=ev(m.L[2],l);H=ev(E,h)*ev(S,h);W=ev(B,h)*a[j]+ev(E,h)*d[j]
  H3=lh*ev(S,h)*a[j]-ev(m.L[3],l)*W;H4=lh*H*r4[j]-ev(m.L[4],l)*W;scale=uc*ev(L.fac(o[:j]+o[j+1:4]),h)if j<4 else uc
  r.append([scale*v for v in(H3,l*H3,H4,-ev(m.L[4],h)*W)])
 return [det([r[j]for j in ix])for ix in combinations(range(5),4)]
def gram(p,q,data,K,z):
 m,o,r4,Fc,D,Y,SB=model(p,q,K,z);tau=K(data['tau']);s5=Y/D;p5=tau/D;pk=QC(K);split={k:data[k]for k in ('s','v','f')};pr=lambda a:list(map(int,a.polynomial()))
 if pk([K(data['v']),-K(data['s']),K(1)]).roots()and not pk([p5,-s5,K(1)]).roots():split.update(s=pr(s5),v=pr(p5))
 F,zz,_,_,ext=prev.l.fields(p,split);to=lambda v:ev(v,zz);s4,v4,t=map(to,(data['s'],data['v'],data['tau']));s5,p5=to(pr(s5)),to(pr(p5));m,o,r4,Fc,D,Y,SB=model(p,q,F,zz);pk=QC(F)
 rs=[v for v,j in pk([v4,-s4,F(1)]).roots()];es=[v for v,j in pk([p5,-s5,F(1)]).roots()];assert len(rs)==len(es)==2;want=to(data['unit']);zero=F(0)
 for r,s in (rs,rs[::-1]):
  hs,w,ff,W=seven(m,o,Fc,r,s,t,D,Y);S=SB(t)[0];R=[v/ev(S,h)for v,h in zip(W,hs)]
  mom=[m.mm[2][k]-sum(v*h**k for v,h in zip(R,hs))for k in (0,1)];nn=[m.mu(2,[zero]*k+m.L[3])-sum(v*a*h**k for v,a,h in zip(R,ff,hs))for k in (0,1)]
  Q=m.mu(2,mul(m.L[3],m.L[3]))-sum(v*a*a for v,a in zip(R,ff))
  for e,f in (es,es[::-1]):
   a=(mom[1]-f*mom[0])/(e-f);b=mom[0]-a;c=(nn[1]-f*nn[0])/(e-f);d=nn[0]-c;val=(e-f)**2*(a*b*Q-b*c*c-a*d*d);assert val==want and val!=zero
 return ext
def run():
 z=json.loads((here/'joint.json').read_text());C=json.loads((here/'projection.json').read_text())
 for ps,ds in sorted(z.items(),key=lambda t:int(t[0])):
  p=int(ps);q=ds['q'];tensor_control(p,q,C[ps]);tall=[0,0,0];exts=[]
  for v in ds['parts']:
   f=P(v['f'],p);K=FC(modulus=PC(p)(v['f']),fq_type='FQ_NMOD');pol=QC(K);x=pol.gen();extract=lambda f0:K(list(map(int,P(f0,p)%f)));var=extract([0,1]);et=None if v['et']is None else K(v['et']);full=[[extract(b)if et is None else extract(a)+et*extract(b)for a,b in row]for row in C[ps]['mat']]
   ts=[[pol([r[j]])+x*pol([r[3+j]])for j in range(3)]for r in full];g=reduce(lambda a,b:a.gcd(b),(prev.det3(*rr)for rr in combinations(ts,3)));d=len(v['f'])-1;assert prev.three([r[3:]for r in full],3)
   if v['kind']=='empty-line':assert g.is_one();tall[0]+=d;continue
   tt=K(v['tau']);assert g.degree()==1 and g(tt)==K(0);fr=prev.three([[a(tt)for a in r]for r in ts],2);assert fr[1]==fr[0]*K(v['v']) and fr[2]==-fr[0]*K(v['s'])
   qs=quart(p,q,K,var,v)
   if et is None:
    assert all(w==K(0)for w in qs);exts.append(gram(p,q,v,K,var));tall[1]+=d
   else:assert all(w!=K(0)for w in qs) and qs[0]==K(v['unit']);tall[2]+=d
  assert tall==[45,3,87];print(p,'opposite tau-pencil solve, finite five individual-mass pooled quartics and both literal fourth/fifth orders for infinite eta; base degrees',tall,'absolute Gram splitting degrees',exts)
if __name__=='__main__':run()
