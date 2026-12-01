from original import orig
from flint import nmod_poly,fq_default_poly_ctx,fq_default_ctx,fmpz_mod_poly_ctx
from math import prod
from collections import Counter
def hor(c,z):
 t=z*0
 for a in list(c)[::-1]:t=t*z+a
 return t
def mod(f,p,Y):
 dd={}
 for (i,j,k,l),a in f.to_dict().items():dd[i,j]=(dd.get((i,j),0)+int(a.p)*pow(int(a.q),-1,p)*pow(Y,k,p))%p
 return [nmod_poly([dd.get((i,j),0) for i in range(f.degrees()[0]+1)],p) for j in range(f.degrees()[1]+1)]
def normres(a,b):
 if b.is_zero():return a[0]*0
 if b.degree()==0:return b[0]**a.degree()
 r=a%b;return (-1)**(a.degree()*b.degree())*b.leading_coefficient()**(a.degree()-r.degree())*normres(b,r)

def det(rows,mod):
 one=rows[0][0]**0;acc={0:one}
 for row in rows:
  tmp={}
  for mask,q in acc.items():
   for j,z in enumerate(row):
    if mask>>j&1:continue
    e=mask|1<<j;tmp[e]=tmp.get(e,one*0)+(-1)**((mask>>(j+1)).bit_count())*((q*z)%mod)
  acc=tmp
 return acc[(1<<len(rows))-1]%mod
def run(p,Y,check):
 cub=Y is not None;ff,ee,tt,cl0,ck0,de,lbe,cbe=map(lambda z:mod(z,p,Y or 0),orig(cub));f0=ff[0];assert f0.degree()==(17 if cub else 74)
 A=nmod_poly([-2,0,1],p).roots()[0][0]+2;A=int(A);B=(4-A)%p
 if cub:assert (cl0[0].degree(),ck0[0].degree())==(6,4) and cl0[0].gcd(ck0[0])==1
 cnt=Counter();items=[]
 for fg,ng in f0.factor()[1]:
  assert ng==1;dg=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));R=fq_default_poly_ctx(F);g=F.gen() if dg>1 else F(-int(fg[0]));U=R.gen();x=1-g
  ev=lambda f:hor(list(map(int,f.coeffs())),g);sp=lambda cs:R([ev(f) for f in cs]);E,T=map(sp,(ee,tt));G=E.gcd(T);cnt['head',ng,E.degree(),T.degree(),G.degree()]+=dg
  if G.degree()!=1:
   print('fifth nonregular fourth',p,Y,dg,ng,fg,G.degree(),E.degree(),T.degree(),flush=True)
   if check:assert G.degree()==1
   else:continue
  s=-G[0]/G[1];y=F(Y) if cub else (3*s-1)/2;be=g*y;cl,ck,D,lb,cb=(sp(cs)(s) for cs in (cl0,ck0,de,lbe,cbe));guards=[g,cl,ck,D,lb,cb,s-A,s-B,y-A,y-B,y-s]
  bad=[i for i,z in enumerate(guards) if z.is_zero()]
  if bad:
   print('fifth exceptional guard',p,Y,dg,ng,'bad',bad,flush=True)
   if check:assert not bad
   else:continue
  L=lambda z:hor([1,-20,90,-140,70],z)/70;l1=lambda z:z-F(1)/2;l2=lambda z:z*z-z+F(1)/6;l3=lambda z:z**3-3*z*z/2+3*z/5-F(1)/20;K=lambda t:1+12*l1(t)*l1(be)+180*l2(t)*l2(be)+2800*l3(t)*l3(be)
  # Use the direct un-normalized head coefficients; orig removed a common v from all three.
  a=(F(A)-1)/2;b=(F(B)-1)/2;la,lb0,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);CL=a*kb-b*ka;CK=b*la-a*lb0;D0=la*kb-lb0*ka;cp=CL*L(U)+CK*K(U);assert cl*CK==ck*CL and cl*D0==D*CL
  k=1+2*U-U*U;H=-2+U+4*U*U-U**3;J=2+3*U-12*U*U+4*U**3;c=x-g*U;cn=hor(cp.coeffs(),c);wit=1
  for rear in (True,False):
   d=x-g*(2-U if rear else 2*U);dn=hor(cp.coeffs(),d)
   if rear:raw=(2-U)*cn-U*dn+2*(U-1)*k*cp(x);qu,rm=divmod(raw,U*(U-1)*(U-2));assert rm.is_zero() and qu.degree()==2
   else:raw=H*dn+2*J*cn-k*J*cp(x);qu,rm=divmod(raw,U*U);assert rm.is_zero() and qu.degree()==5
   sv=[g*A,g*B,g*s,x,c,d];rows=[];rden=k*(x-c)
   for i,t in enumerate(sv):
    z=R([t]) if i<4 else t
    if i<3:wt=rden*cp(t);rhs=(k*(t-c)*cp(x)+(x-t)*cn)*(t-be)*L(t)
    else:wt=R.one() if i==3 else (k if i==4 or rear else -k*J);rhs=(z-be)*L(z)*(H if i==5 and not rear else 1)
    rows.append([(wt*z**j)%qu for j in range(5)]+[rhs%qu])
   out=det(rows,qu);c0=qu.gcd(out);cnt['rear',rear,c0.degree()]+=dg*qu.degree()
   if c0.degree():
    print('fifth rear common',p,Y,dg,ng,rear,c0.degree(),flush=True)
    if check:assert c0.degree()==0
   else:wit=wit*int(normres(qu,out).norm())%p
  items.append((fg,wit))
 print('marked fifth/literal fourth STAR census',p,Y,sorted(cnt.items(),key=str),flush=True)
 assert sum(z.degree() for z,t in items)==f0.degree() and len(cnt)==3 and cnt['head',1,2 if cub else 5,2 if cub else 6,1]==f0.degree();return f0,items
