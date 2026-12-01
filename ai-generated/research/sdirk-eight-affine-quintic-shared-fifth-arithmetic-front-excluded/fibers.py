from original import orig,projections
from flint import nmod_mpoly_ctx

from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
def hor(c,z):
 t=z*0
 for a in list(c)[::-1]:t=t*z+a
 return t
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
def run(p,v,strict=False):
 R=nmod_mpoly_ctx.get(('g','s','y'),p)
 def red(f):
  dd={}
  for (i,j,k,l),a0 in f.to_dict().items():dd[i,j,k]=(dd.get((i,j,k),0)+int(a0.p)*pow(int(a0.q),-1,p)*pow(v,l,p))%p
  return R.from_dict(dd)
 E,M,F=map(red,orig(False,False)[:3]);RR,yy,jj,mlin=map(red,projections());I=lambda q:pow(q,-1,p);A=(2+2*v)%p;B=(3+4*v)%p;m=(1+6*v)*I(2)%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p
 assert RR==E.resultant(F,0) and RR.degrees()==(0,35,48);assert RR.resultant(M,1)==yy*jj**36
 un=lambda f:nmod_poly([int(f.to_dict().get((0,0,i),0)) for i in range(f.degrees()[2]+1)],p);small=un(yy);Jf=un(jj);assert small.degree()==149 and small.gcd(Jf)==1 and len(Jf.roots())==3
 cnt=Counter();items=[]
 for fy,ng in small.factor()[1]+Jf.factor()[1]:
  assert ng==1;deg=fy.degree();special=Jf%fy==0;G=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fy.coeffs()))));P=fq_default_poly_ctx(G);y=G.gen() if deg>1 else G(-int(fy[0]));U=P.gen();zero=P.zero()
  def at(f,s=None):
   if s is None:
    dd={}
    for (i,j,k),c0 in f.to_dict().items():assert i==0;dd[j]=dd.get(j,G(0))+int(c0)*y**k
   else:
    dd={}
    for (i,j,k),c0 in f.to_dict().items():dd[i]=dd.get(i,G(0))+int(c0)*y**k*s**j
   return P([dd.get(i,G(0)) for i in range(max(dd)+1)])
  MM,r0=at(M),at(RR);ss=MM.gcd(r0);cnt['fourth',special,MM.degree(),r0.degree(),ss.degree()]+=deg
  if special:
   md=at(mlin);assert md.degree()==1 and (U-y)*md==MM and ss==U-y and md.gcd(r0)==1
   continue
  assert (MM.degree(),r0.degree(),ss.degree())==(3,35,1)
  s=-ss[0]/ss[1];pa,pc=at(E,s),at(F,s);dd=pa.gcd(pc);cnt['diagonal',special,pa.degree(),pc.degree(),dd.degree()]+=deg
  assert (pa.degree(),pc.degree(),dd.degree())==(9,4,1)
  g=-dd[0]/dd[1];be=g*y;x=1-g
  L=lambda z:hor([1,-20,90,-140,70],z)/70;l1=lambda z:z-G(1)/2;l2=lambda z:z*z-z+G(1)/6;l3=lambda z:z**3-3*z*z/2+3*z/5-G(1)/20;K=lambda t:1+12*l1(t)*l1(be)+180*l2(t)*l2(be)+2800*l3(t)*l3(be);la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);cl=a*kb-b*ka;ck=b*la-a*lb;de=la*kb-lb*ka;cp=cl*L(U)+ck*K(U);guard=[g,cl,ck,de,L(be),cp(be),s-A,s-B,y-A,y-B,y-s];bad=[i for i,z in enumerate(guard) if z.is_zero()]
  assert not bad
  sg=[g*A,g*B,g*s,x];k=1+2*U-U*U;H=-2+U+4*U*U-U**3;J=2+3*U-12*U*U+4*U**3;c=x-g*U;cn=hor(cp.coeffs(),c);wit=1
  for rear in (True,False):
   d=x-g*(2-U if rear else 2*U);dn=hor(cp.coeffs(),d)
   if rear:raw=(2-U)*cn-U*dn+2*(U-1)*k*cp(x);qu,rem=divmod(raw,U*(U-1)*(U-2));assert rem.is_zero() and qu.degree()==2
   else:raw=H*dn+2*J*cn-k*J*cp(x);qu,rem=divmod(raw,U*U);assert rem.is_zero() and qu.degree()==5
   rows=[];rd=k*(x-c)
   for i,t in enumerate(sg+[c,d]):
    z=P([t]) if i<4 else t
    if i<3:wt=rd*cp(t);rhs=(k*(t-c)*cp(x)+(x-t)*cn)*(t-be)*L(t)
    else:wt=P.one() if i==3 else (k if i==4 or rear else -k*J);rhs=(z-be)*L(z)*(H if i==5 and not rear else 1)
    rows.append([(wt*z**j)%qu for j in range(5)]+[rhs%qu])
   out=det(rows,qu);cd=qu.gcd(out).degree();cnt['rear',special,rear,cd]+=deg*qu.degree()
   assert cd==0;wit=wit*int(normres(qu,out).norm())%p
  items.append((fy,wit))
 print('verified marked fifth arithmetic complete',p,v,sorted(cnt.items(),key=str),flush=True)
 assert sum(f.degree() for f,x in items)==149 and cnt==Counter({('fourth',True,2,26,1):3,('fourth',False,3,35,1):149,('diagonal',False,9,4,1):149,('rear',False,True,0):298,('rear',False,False,0):745});return small,items
