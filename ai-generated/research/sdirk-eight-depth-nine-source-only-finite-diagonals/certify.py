"""Complete original-calibration slices and physical source-column reconstruction."""
from __future__ import annotations
from math import factorial
from flint import nmod_poly as F,fq_default_ctx as Field,fmpz_mod_poly_ctx as PC
from pathlib import Path
import sys,os,json
R=Path(__file__).resolve().parent;D=R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent';sys.path.insert(0,str(D))
import algebra as m
o=m.o
def lin(A,b):
 M=[list(r)+[z]for r,z in zip(A,b)];n=len(b);assert all(len(r)==n+1 for r in M)
 for i in range(n):
  j=next((j for j in range(i,n)if not M[j][i].is_zero()),None);assert j is not None,'matrix not invertible'
  M[i],M[j]=M[j],M[i];z=M[i][i];M[i]=[t/z for t in M[i]]
  for j in range(n):
   if i!=j:z=M[j][i];M[j]=[t-z*q for t,q in zip(M[j],M[i])]
 return [r[-1]for r in M]
def H3(K,g,u,x,clean=False):
 z=K(0);u1=K(1);beta=1+2*u-u*u;k=4*u-beta*(2-u);s=3*u-2;t=g*u;assert not k.is_zero() and not s.is_zero()
 n21=2*t*s/k;h=x-g;hh=[z,t,2*t];Y=[z,z,n21*t];off=g*g/2
 d=[off+g*y-y*y/2+j for y,j in zip(hh,Y)]
 M=[[u1]*3,[2*y*y-w-h*y for y,w in zip(hh,Y)],[h*y-beta*w for y,w in zip(hh,d)]]
 b=[h,z,-h*(off+g*h-h*h/2)]
 if clean:M[-1]=hh;b[-1]=-(off+g*h-h*h/2)
 n=lin(M,b);V=2*s*(h-t)*h-2*k*sum((a*b for a,b in zip(hh,n)),z)
 assert not n[-1].is_zero() and not V.is_zero(),'row3 tap or accelerator zero'
 return V,[[],[t],[2*t-n21,n21],n]
def physical(K,g,u,v,a,d):
 z=K(0);ei=K(1);E=o.pairs(g,u,a);O=o.pairs(g,v,d)
 def mat(w):return [[o.integral(x if w=='I'else o.N(x,g)if w=='N'else o.C(x),y) for x in E]for y in O]
 B,T,C=map(mat,'INC');W=T[0][0];assert not W.is_zero() and not m.det(B).is_zero(),'carrier failure'
 ro=T[0][1]/W;sig=T[1][0]/W;x=(C[1][0]-sig*C[0][0])/(B[1][0]-sig*B[0][0]);y=(C[0][1]-ro*C[0][0])/(B[0][1]-ro*B[0][0])
 cs=[g,g*(1+u),g*(1+2*u),a,x,y,1-d,1-g*(1+2*v),1-g*(1+v),1-g];hh=[h-g for h in cs]
 same=[(i,j)for i in range(10)for j in range(i)if (cs[i]-cs[j]).is_zero()]
 RsH,don=H3(K,g,v,d);FH,ns=H3(K,g,u,a,True);assert (1+2*u-u*u).is_zero()
 def mom(j,k):
  p=[K(0)]*k+[K(factorial(k))]
  for _ in range(6-j):p=o.N(p,g)
  return o.integral(p,o.head(g,v))/40320
 def vand(clocks,ys):
  return lin([[q**k for q in clocks]for k in range(len(clocks))],ys)
 rs={j:[z]+vand(cs[1:j+1],[mom(j,k)for k in range(j)]) for j in [3,4,5,6]}
 assert all(not w[-1].is_zero()for w in rs.values()),'r_j(j) zero'
 for j in [4,5,6]:
  row=[(rs[j-1][i]-sum((rs[j][k]*ns[k][i]for k in range(i+1,j)),z))/rs[j][j]for i in range(j)];assert not row[-1].is_zero()
  ns.append(row)
 src=lambda n,h:sum((k*j for k,j in zip(n,h)),z)
 nh=[src(n,hh)for n in ns];c2=[g*g/2+g*h-h*h/2+j for h,j in zip(hh,nh)]
 sums=[(sum(n,z)-hh[i]).is_zero()for i,n in enumerate(ns)]
 cleans=[w.is_zero()for w in c2]
 c3=[src(n,[2*h*h-y-hh[i]*h for h,y in zip(hh,nh)]).is_zero()for i,n in enumerate(ns)]
 inds=[1,2,3,4,5,7,8,9];b6=rs[6][6]/RsH;bs={6:b6};bb=vand([cs[i]for i in inds],[ei/(k+1)-b6*cs[6]**k for k in range(8)]);bs.update(zip(inds,bb));bs[0]=z
 assert all(not bs[i].is_zero()for i in range(1,10)),'zero quadrature weight'
 ts={i:(z if i==0 else bs[i]*ns[i][0])for i in range(7)}
 tail=[7,8,9];tt=vand([cs[i]for i in tail],[-sum((cs[i]**k*ts[i]for i in range(7)),z)for k in range(3)]);ts.update(zip(tail,tt))
 pure=[sum((cs[i]**k*ts[i]for i in range(10)),z) for k in range(5)]
 sq=[sum((cs[i]**k*ts[i]**2/bs[i]for i in range(1,10)),z)for k in range(2)]
 assert not same and all(sums) and not cleans[0] and all(cleans[1:]) and all(c3) and all(w.is_zero()for w in pure) and all(not w.is_zero()for w in sq)
 assert all((sum((bs[i]*cs[i]**k for i in range(10)),z)-ei/(k+1)).is_zero()for k in range(8))
 enc=lambda e:list(map(int,e.to_list()));E0=lambda t:list(map(enc,t))
 return dict(clocks=E0(cs),weights=E0([bs[i]for i in range(10)]),source=E0([z]+[ts[i]/bs[i]for i in range(1,10)]),times=E0([ts[i]for i in range(10)]),norms=E0(sq),early=[E0(r)for r in ns],rear=[E0(r)for r in don],row={j:E0(r)for j,r in rs.items()})
def site(p,gg,uu):
 assert (uu*uu-2*uu-1)%p==0 and (2*uu-2)%p!=0
 V=F([0,1],p);q,J=m.core(gg,uu,V);h=gg**4*uu**3*(uu-1)**2*(uu-2)*V**3*(V-1)**2*(V-2);Q=[e//h for e in q];assert all(t*h==r for t,r in zip(Q,q))
 r=Q[0]*Q[3]-Q[1]*Q[2];S,remain=divmod(r,h*168955354770571264);assert remain.is_zero() and S.degree()==18 and S.gcd(Q[0]).is_one() and S.gcd(S.derivative()).is_one()
 out=[]
 for f,e in sorted(S.factor()[1],key=lambda pair:pair[0].degree()):
  assert e==1
  if f.degree()==1:K=Field(p,1);v=K(-int(f[0])*pow(int(f[1]),-1,p)%p)
  else:K=Field(modulus=PC(p)(list(map(int,f))),var='v');v=K.gen()
  at=lambda s:sum((int(t)*v**i for i,t in enumerate(s)),K(0));L=[at(t)for t in Q];a=L[1]/L[0];d=L[2]/L[0];g=K(gg);u=K(uu);assert all(t.is_zero()for t in m.raw(g,u,v,a,d))
  w=physical(K,g,u,v,a,d);w['factor']=list(map(int,f));out.append(w)
 print('complete place',p,gg,uu,'opposite degrees',[len(s['factor'])-1 for s in out],'; original three clock maps, actual signed prefix, all nine nonfirst weights and source-column taps; 5 linear zero, both square readings nonzero')
 return dict(p=p,g=gg,u=uu,S=list(map(int,S)),parts=out)
def main():
 d=[site(1009,4,440),site(97,3,84)];assert [[len(r['factor'])-1 for r in t['parts']]for t in d]==[[18],[2,4,12]]
 p=R/'controls.json';j=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(j)
 else:assert p.read_text()==j
if __name__=='__main__':main()
