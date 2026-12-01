"""Actual original source-only chart at the true central double; no signed square."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,nmod_poly as U,fq_default_ctx as Fq,fq_default_poly_ctx as Fqp,fmpz_mod_poly_ctx as MP
from math import prod
import json,sys
D=Path(__file__).resolve().parent
def load(n,p):return SourceFileLoader(n,str(p)).load_module()
ce=load('cleanDepthEightModels',D.parent/'sdirk-eight-depth-eight-double-four-finite-diagonals/certify.py')
def data0():
 d=json.loads((D.parent/'sdirk-eight-depth-eight-central-strict-pair-cubic/controls.json').read_text())['coefficients'];mu=Z([-1,-2,1]);u=Z([0,1]);co=[Z([])for i in range(43)]
 for i,j,a in d:co[i]+=a*(u**j%mu)
 return [z%mu for z in co]
def sortfs(q):return sorted(q.factor()[1],key=lambda t:(t[0].degree(),str(t[0])))
def mu(g,u,v):
 W=lambda word:ce.Q.central(word,g,u,v);den=W('INN');a=W('CNN');d=W('NNC')
 return W('NNN'),den**2*W('CNC')-den*(a*W('INC')+d*W('CNI'))+a*d*W('INI')
def prefix(q,hp,g,u,y,x3,m00,m10,other):
 F,iv,sol=ce.tower(q,hp);G=F(g);U=F(u);V=F(y);z=F(0);o=F(1);t=G*U;s=2*t*(3*U-2)*iv(4*U);h=[z,t,2*t];n2=[z,z,s*t];n=[[],[t],[2*t-s,s]];kk=4*U;d0=F(G*G*iv(2))
 wread=lambda word:F(ce.Q.central(word,g,u,y));den=wread('INN');a=F(x3);ff=F(wread('NNC')*iv(den))
 def row(la,final):
  zz=F(la-G);yy=F(zz*zz*iv(2)-G*zz-d0);siz=4 if final else 3
  rr=[[o]*siz,h[:siz],[F(2*j*j-e-zz*j)for j,e in zip(h[:siz],n2[:siz])]];rhs=[zz,yy,z]
  if final:
   hh=F(2*(3*U-2)*(zz-t)*zz-2*kk*yy);h3=F(2*(3*U-2)*(h[3]-t)*h[3]-2*kk*n2[3]);assert not h3.is_zero();rho=F((la-F(m00))*iv(F(m10)));rr.append([z,z,z,F(rho*h3)]);rhs.append(F((la-a)*hh))
  ns=sol(rr,rhs);n.append(ns);h.append(zz);n2.append(yy)
 row(a,False);la=F(q.gen());row(la,True);row(F(other-la),True)
 clk=[F(G+j)for j in h]+[ff,F(1-G*(1+2*V)),F(1-G*(1+V)),F(1-G)]
 return F,iv,sol,clk,n
def scalar(z):return [int(a)for a in z.to_list()]
def run():
 co=data0();assert not co[-1].is_zero()and not co[0].is_zero()
 record=[];print('exact specialization C(g,U) in Z[U]/(U^2-2U-1) has degree 42 in g, nonzero constant')
 for p,u,ds in [(1031,559,[42]),(1009,571,[1,41])]:
  assert int(U([-1,-2,1],p)(u))==0 and(2*u-2)%p
  G=U([int(z(u))for z in co],p);assert G.degree()==42 and G[0]and G.gcd(G.derivative()).is_one()
  parts=sortfs(G);assert [d.degree()for d,e in parts]==ds and all(e==1 for d,e in parts);print('place',p,'U=',u,'full squarefree gamma factor degrees',ds)
  for d,e in parts:
   k=Fq(modulus=MP(p)(list(map(int,d))),var='g')if d.degree()>1 else Fq(p,1);g=k.gen()if d.degree()>1 else k(-int(d[0])*pow(int(d[1]),-1,p)%p);q=Fqp(k);s=k(u);m,h=mu(q([g]),u,q.gen());vf=m.gcd(h);assert m.degree()==3 and h.degree()==9 and vf.degree()==1
   v=-vf[0]/vf[1];x,ch,a,c=ce.center(g,s,v,q);fa=sortfs(ch);hp=fa[0][0];shape=[w.degree()for w,e in fa];assert shape==([2]if d.degree()==1 else[1,1])
   F,iv,sol,cl,nn=prefix(q,hp,g,s,v,x,a,c,-ch[1]);z=F(0);o=F(1);G0=F(g)
   assert all(not F(cl[j]-cl[i]).is_zero()for i in range(1,10)for j in range(i+1,10))
   f=[F(nn[i][0]*prod(cl[i]-c for c in cl[6:]))if i<=5 else z for i in range(1,10)]
   mat=[[F(c**j)for c in cl[1:]]for j in range(8)]+[f];bs=[z]+sol(mat,[iv(j+1)for j in range(8)]+[z]);assert all(not a.is_zero()for a in bs[1:])
   n0=[z]+[nn[i][0]for i in range(1,6)];w=[F(a*b)for a,b in zip(bs,n0)];m=[[F(c**k0)for c in cl[6:]]for k0 in range(4)];rhs=[F(-sum((j*y**k0 for j,y in zip(w,cl[:6])),z))for k0 in range(4)];w+=sol(m,rhs);n0+= [F(w[i]*iv(bs[i]))for i in range(6,10)]
   assert all(F(sum((wi*a**j for wi,a in zip(w,cl)),z)).is_zero()for j in range(5));square=F(sum((h*j for h,j in zip(w,n0)),z));assert not square.is_zero()
   if hp.degree()==1:
    enc=lambda e:scalar(F(e)[0]);field=list(map(int,d))
   else:
    assert d.degree()==1;enc=lambda e:[scalar(j)[0]if not j.is_zero()else 0 for j in F(e)];field=[int(scalar(vv)[0]) if not vv.is_zero()else 0 for vv in hp]
   record.append(dict(p=p,u=u,degree=d.degree(),gammaFactor=list(map(int,d)),otherRatio=scalar(v),clockFactor=[scalar(vv)for vv in hp],clockShape=shape,workField=field,clocks=[enc(a)for a in cl],b=[enc(a)for a in bs],w=[enc(a)for a in w],n=[enc(a)for a in n0],square=enc(square)))
   print(' gamma degree',d.degree(),'; unique opposite ratio, middle degree pattern',shape,'; both ordinary rows, nine true weight units, four tail-product pivots; strict-square remainder degree',len(enc(square))-1,'constant',enc(square)[0])
 f=D/'places.json'
 if '--emit'in sys.argv:f.write_text(json.dumps(record,separators=(',',':'))+'\n')
 else:assert record==json.loads(f.read_text())
if __name__=='__main__':run()
