"""A complete degree-preserving place of the actual middle doubleton, with both central eigenvalues."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,nmod_poly as NP,fmpz_mod_mpoly_ctx as Mctx,fmpz_mod_poly_ctx as Pctx,fq_default_ctx as Fq,fq_default_poly_ctx as FP
import json,os
R=Path(__file__).resolve().parent;old=SourceFileLoader('cuts',str(R.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/cuts.py')).load_module();Q=old.q
def faclist(p):return sorted(p.factor()[1],key=lambda t:(t[0].degree(),str(t[0])))
def start(g,p):
 X=Z([0,1]);T=NP([int(h)%p for h in old.theta(4,g,X)],p);assert T.degree()==126
 ctx=Mctx.get(('u','v'),p);u,v=ctx.gens();M=Q.central('NNN',g,u,v);V=ctx.from_dict({(0,i):int(t) for i,t in enumerate(T)});D=V.resultant(M,1).to_dict();assert all(j==0 for i,j in D)
 C=NP([int(D.get((i,0),0)) for i in range(379)],p);G=T.gcd(C);assert G.degree()==18
 for d,e in faclist(G):
  assert e==1
  f=Fq(modulus=Pctx(p)([int(z) for z in d]),var='u');y=FP(f);u=f.gen();v=y.gen();r=y([int(h) for h in T]).gcd(Q.central('NNN',g,y([u]),v));assert r.degree()==1
  yield [int(z) for z in d],f,y,u,-r[0]/r[1]
def tower(q,s):
 F=lambda a:q(a)%s;zero=q.zero()
 def inv(a):
  d,r,_=F(a).xgcd(s);assert d==1 and F(r*F(a))==1;return r
 def solve(A,b):
  n=len(A);M=[[F(z) for z in r]+[F(v)] for r,v in zip(A,b)]
  for i in range(n):
   j=next(j for j in range(i,n) if not M[j][i].is_zero());M[i],M[j]=M[j],M[i];c=inv(M[i][i]);M[i]=[F(c*h) for h in M[i]]
   for j in range(n):
    if j!=i:w=M[j][i];M[j]=[F(a-w*b) for a,b in zip(M[j],M[i])]
  return [r[-1] for r in M]
 return F,inv,solve
def center(g,u,v,q):
 W=lambda w:Q.central(w,g,u,v);D=W('INN');assert not D.is_zero();x=W('CNN')/D;y=W('NNC')/D
 def pair(r,c,mid):
  ops={'N':(('N',1),),'R':(('C',1),('I',-x)),'L':(('C',1),('I',-y))}
  return sum((a*b*W(s+mid+t) for s,a in ops[c] for t,b in ops[r]),g*0)
 B=[[pair(r,c,'') for c in ('N','R')] for r in ('N','L')];K=[[pair(r,c,'C') for c in ('N','R')] for r in ('N','L')]
 a,b=B[0];c,d=B[1];de=a*d-b*c;assert not de.is_zero()
 M=[[(d*K[0][j]-b*K[1][j])/de for j in (0,1)],[(-c*K[0][j]+a*K[1][j])/de for j in (0,1)]]
 a,b=M[0];c,d=M[1];assert not c.is_zero();ch=q([a*d-b*c,-a-d,1]);assert ch.gcd(ch.derivative()).degree()==0
 return x,ch,a,c
def actual(q,hpol,g,u,x3,m00,m10,receipt=False):
 F,inv,lin=tower(q,hpol);G=F(g);T=F(g*u);X=F(x3);sd=F(3*u-2);k=F(4*u-(1+2*u-u**2)*(2-u));s=F(2*T*sd*inv(k));hh=[F(0),T,2*T];nh=[F(0),F(0),F(s*T)];beta=F(1+2*u-u**2);d0=F(g*g/2);ns=[[],[T],[2*T-s,s]];zero=q.zero();half=inv(2)
 def row(h,last):
  ds=[F(d0+G*x-x*x*half+y) for x,y in zip(hh,nh)];rr=[[F(1)]*len(hh),[F(2*x*x-y-h*x) for x,y in zip(hh,nh)],[F(h*x-beta*y) for x,y in zip(hh,ds)]];rhs=[h,F(0),F(-h*(d0+G*h-h*h*half))]
  if last:
   z=F(h+G-X);ratio=F((h+G-F(m00))*inv(F(m10)));v3=F(2*sd*(hh[-1]-T)*hh[-1]-2*k*nh[-1]);assert not v3.is_zero()
   rr.append([F(2*k*z*x+(ratio*v3 if j==3 else 0)) for j,x in enumerate(hh)]);rhs.append(F(2*sd*z*(h-T)*h))
  n=lin(rr,rhs);ns.append(n);nh.append(F(sum((a*b for a,b in zip(n,hh)),zero)));hh.append(h)
 row(F(X-G),False);row(F(q.gen()-G),True)
 ds=[F(d0+G*x-x*x*half+y) for x,y in zip(hh,nh)];cs=[F(G+x) for x in hh];ones=[F(1)]*5
 def N(a):return [F(sum((h*k for h,k in zip(rr,a)),zero)) for rr in ns]
 def A(a):return [F(w+G*z) for w,z in zip(N(a),a)]
 def C(a):return [F(w*z) for w,z in zip(cs,a)]
 def RR(a):return [F(x-y-z) for x,y,z in zip(C(A(a)),A(C(a)),A(A(a)))]
 cols=list(zip(*(RR(a) for a in [ones,cs,C(cs),N(N(ones))])))
 def residual(w):
  coef=lin(cols[:4],w[:4]);return F(sum((a*b for a,b in zip(cols[4],coef)),zero)-w[4])
 delta=residual([F(x*x) for x in ds]);assert not delta.is_zero()
 for w in [C(C(ds)),C(N(ds)),N(N(ds)),N(C(ds))]:assert residual(w).is_zero()
 if receipt:
  w=lin([list(z) for z in zip(*cols[:4])],[-h for h in cols[4]])+[F(1)]
  mat=[list(z) for z in zip(*cols)]+[[F(x*x) for x in ds]]
  assert all(F(sum((a*b for a,b in zip(w,z)),zero)).is_zero() for z in mat[:4])
  assert not F(sum((a*b for a,b in zip(w,mat[4])),zero)).is_zero();return w,mat
 return delta
def serialize(z):return [[int(c) for c in a.to_list()] for a in z]
def run(g=3,p=1009):
 out=[]
 for d,f,q,u,v in start(g,p):
  x,ch,a,c=center(f(g),u,v,q);site=[]
  for hpol,m in faclist(ch):
   assert m==1;delta=actual(q,hpol,f(g),u,x,a,c);site.append({'clockFactor':serialize(hpol),'nonzeroDefectSquare':serialize(delta)})
  print('ratio degree',len(d)-1,'unique rear ratio, unit layer-3 and spectral pivots; paid central factor degrees',[len(i['clockFactor'])-1 for i in site],'all d² nonzero, four chain controls zero')
  out.append({'initialFactor':d,'rearRatio':[int(k) for k in v.to_list()],'central':site})
 assert sorted(len(s['initialFactor'])-1 for s in out)==[2,3,3,5,5]
 return out
if __name__=='__main__':
 out=run();s=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';w=R/'place.json'
 if os.environ.get('RK8_EMIT')=='1':w.write_text(s)
 else:assert w.read_text()==s
