"""Closed integral heads at an actually silent zero-amplitude fourth or fifth.
Small quartic terminal multiplication determinants, without any guess of a resulting root."""
from early import *
from hashlib import sha256
def eip(C,zs,vs,alt=False):
 X=C.gen()
 if alt:
  f=C.zero()
  for j,z in enumerate(zs):
   pr=C.one();den=z**0
   for k,t in enumerate(zs):
    if j!=k:pr*=X-t;den*=z-t
   f+=pr*(vs[j]/den)
  return f
 f=C.zero();pad=C.one()
 for z,h in zip(zs,vs):f+=pad*((h-f(z))/pad(z));pad*=X-z
 return f
def detK(K,M):
 n=len(M);f=K.one()
 for j in range(n):
  at=next((k for k in range(j,n) if M[k][j]!=K.zero()),None)
  assert at is not None,'singular multiplication'
  if at!=j:M[j],M[at]=M[at],M[j];f=-f
  v=M[j][j];f*=v
  for k in range(j+1,n):
   mul=M[k][j]/v
   for l in range(j+1,n):M[k][l]-=mul*M[j][l]
 return f
def terminal(C,K,G,A,B,ha,hb,third,h,x,r,p,alt=False):
 X=C.gen();one=K.one();zero=K.zero();v=[G*A,G*B,G*third,x]
 S=lambda z:z**3-3*z*z/2+3*z/5-one/20
 L=lambda z:z**4-2*z**3+9*z*z/7-2*z/7+one/70
 assert h!=zero and all(S(z)!=zero for z in v) and all(v[k]!=v[j] for k in range(4) for j in range(k))
 T=eip(C,v[:3],[S(z)/a for z,a in zip(v,(ha,hb,h))],alt)
 assert T.degree()==2 and T(x)!=zero
 H0=T*T*L(X);R=eip(C,v,[-H0(z)/S(z) for z in v],alt);U=H0+S(X)*R
 for z in v:U,q=divmod(U,X-z);assert not q
 assert U.degree()==4;u=(x-X)/G;k=1+2*u-u*u
 V=(x-r)*S(X)*T(x)-k*(X-r)*S(x)*T
 if alt:assert U.gcd(V).degree()==0;return 1
 cols=[(X**j*V)%U for j in range(4)]
 det=detK(K,[[cols[j][k] for j in range(4)] for k in range(4)])
 return int(det.norm())%p
def go(front,i,ix,p=1129,V=406,W=273,alt=False):
 fam,zz,ns=parents(front,i);Ea,Et,Pa,Pt,Q5,A0,B0,ha0,hb0,H,D=fam;P0=lambda z:nmod_poly(z,p)
 ad=[base(f,p,V,W) for f in [Ea,Et,Pa,Pt,Q5,H,D,*zz,ns]]
 curves=[]
 if ix==4:
  c=P0([ad[5].get((0,k,0),0) for k in range(4)]);assert c.degree()==3 and c[0];curves=[(c*pow(int(c[3]),-1,p),None)]
 else:
  for n,f in triangles(front,i):
   assert f.degrees()[1]==1 and op(f,1,1)==1
   nn=base(n,p,V,W);b=base(op(f,1,0),p,V,W);c=P0([nn.get((0,0,j),0) for j in range(n.degrees()[2]+1)]);assert c.degree()==n.degrees()[2] and int(c.leading_coefficient())==1
   curves.append((c,b))
 gam=P0([1])
 for c,_ in curves:gam*=c
 assert gam.gcd(gam.derivative())==1 and gam.degree()==(3 if ix==4 else 13 if front=='star' else 21)
 assert (V*V-2)%p==(W*W-15)%p==0
 cnt=weighted=0;crt=P0([]);nfac=0
 for nn,b0 in curves:
  for fac,_ in nn.factor()[1]:
   nfac+=1;local=1;n=fac.degree();K=fq_default_ctx(p,(2 if ix==4 else 1)*n,'z');C=fq_default_poly_ctx(K);X=C.gen();one=K.one();zero=K.zero()
   roots=C([K(int(a)) for a in fac.coeffs()]).roots();assert len(roots)==n;t=roots[0][0]
   A=K(2+V);B=K(2-V if front=='star' else 3+2*V);m=zero if front=='star' else (1+3*K(V))/2;ha=(A-1)/2;hb=(B-1-m)/2
   r=one/2 if i==0 else (5+K(W))/10
   if ix==4:s=t;G=r/s
   else:G=t;s=-sum((K(a)*G**k for (j,v,k),a in b0.items()),zero)
   assert G!=zero
   def ee(j,s=zero,y=zero):
    return sum((K(v)*y**a*s**b*G**c for (a,b,c),v in ad[j].items()),zero)
   x=1-G;hs=ee(5,s);assert s!=A and s!=B and ee(6,s)!=zero
   if ix==4:
    assert hs==zero
    y5=ee(4,s,X);assert y5.degree()==2
    rr=y5.roots();assert sum(e for _,e in rr)==2;ys=[v for v,_ in rr]
   else:
    assert ee(7,s)==ee(8,s)==zero
    ys=[r/G]
   for y in ys:
    assert y!=s and y!=A and y!=B
    if ix==4:
     e3=(y-A)*(y-B)*(y-s);ea=ee(0,s,y);et=ee(1,s,y);pa=ee(2,s,y);pt=ee(3,s,y)
     if ea!=zero:h=ee(5,y)-e3*pa/ea
     else:assert et!=zero;h=ee(5,y)-e3*pt/et
     assert ea*(h-ee(5,y))+e3*pa==et*(h-ee(5,y))+e3*pt==zero;third=y
    else:h=hs;third=s
    local=local*terminal(C,K,G,A,B,ha,hb,third,h,x,r,p,alt)%p;cnt+=1;weighted+=n
   assert local!=0
   block=gam//fac;dd,ib,iq=(block%fac).xgcd(fac);assert dd==1
   crt=(crt+local*block*ib)%gam
 if not alt:
  dd,uf,vf=gam.xgcd(crt);assert dd==1 and gam*uf+crt*vf==1
  seq=[[int(z) for z in v.coeffs()] for v in (gam,crt,uf,vf)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
  print('all true terminal norms',front,i,ix,p,'degrees/LC',[(len(z)-1,z[-1] if z else 0) for z in seq],'digest',dig,flush=True)
  if p==1129:
   import ast
   tag=front+('Center' if i==0 else 'Outer')+('Four' if ix==4 else 'Five')
   raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicZeroFourthFifth.lean').read_text()
   vv=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def '+tag+' : List (List Nat) := '))
   assert ast.literal_eval(vv)[:4]==seq
 print('complete stage',ix,front,i,'place',p,V,W,'prime factors',nfac,'head reps',cnt,'weighted actual candidates checked',weighted,flush=True)
if __name__=='__main__':
 for p,V,W in ((1129,406,273),(3001,952,1019)):
  for ix,f,j in product((4,5),('star','arithmetic'),range(2)):go(f,j,ix,p,V,W)
