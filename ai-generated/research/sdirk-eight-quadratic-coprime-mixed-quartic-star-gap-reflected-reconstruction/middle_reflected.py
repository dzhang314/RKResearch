from chronology import *
@lru_cache(None)
def midrows():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle();J=div(rv(ev(W,0,g-y)-ev(W,0,g)),y);a,b,c,d=[op(J,0,j) for j in (3,2,1,0)];I0=scalar(rv(8*a*a+8*a*b+2*a*c-a*d+2*b*b+b*c))
 x=y;one=g-1-x;two=g-1+x;k=2-x*x;Su=lambda z:ev(S,0,z);Tu=lambda z:ev(T,0,z);raw=rv((1-x)*Su(one)*Tu(two)*Tu(g)-(1+x)*Su(two)*Tu(one)*Tu(g)+2*x*k*Su(g)*Tu(one)*Tu(two));U=scalar(div(div(raw,rv(x*(x*x-1))),D**2));js=ev(J,0,1+x);p0,p1,p2,p3=[op(js,0,j) for j in range(4)];b0,b1,b2=[op(U,0,j) for j in (0,2,4)];q1=scalar(rv(b2*p1*p1-b1*p1*p3+b0*p3*p3));q2=scalar(rv(b2*p0*p0-b1*p0*p2+b0*p2*p2));return [N,I0,q1,q2]
@lru_cache(None)
def origmid():
 fs=midrows();q=proj(fs[0],fs[1],'middle');zz=q.factor()[1];print('middle reflected original fourth spectrum',q.degree(),[(x.degree(),k) for x,k in zz],flush=True);assert q.degree()==1585
 return zz
def midall(p):
 F,P,*qs=midrows();nlist=origmid();red=[modp(q,p,0)[0] for q in (F,P,*qs)];pc=fmpz_mod_poly_ctx(p);mm=lambda z:M([int(a) for a in z.coeffs()],p);rs=[modproj(F,q,p,0,'middle'+str(i)) for i,q in enumerate(qs)];out=[]
 for j,(n,k) in enumerate(nlist):
  ns=mm(n);assert ns.degree()==n.degree();tag='MiddleN'+str(j)+'W'+str(n.degree());cut=next((i for i,r in enumerate(rs) if ns.gcd(r)==1),None)
  if cut is not None:print('middle complete pure fourth cut',p,j,n.degree(),cut,flush=True);out.append((tag,ns,rs[cut]%ns));continue
  missing={6:'sY',7:'YAB',10:'H'}
  if j in missing:
   assert not oldg(prim_guard(None,missing[j]),n)[0];continue
  gd={1:'B0',2:'B0',3:'z',5:'B1',8:'B1',9:'B1'}
  gs=[]
  if j in gd:
   lab=gd[j];G,cs=charpol(prim_guard(None,lab),F,'Middle'+lab);i=next((k for k,q in enumerate(cs) if U(q)%U(n)),None);assert i and i>0;gs=[(modp(G,p,0)[0],[mm(a) for a in cs[i:]],i)]
  og=[ogdeg(q,n) for q in (F,P)];vals=[]
  for sf,se in ns.factor()[1]:
   K=fq_default_ctx(modulus=pc([int(a) for a in sf.coeffs()]));PP=fq_default_poly_ctx(K);er=lambda z:K([int(a) for a in (z%sf).coeffs()]);by=lambda c:PP([er(x) for x in c]);vv=list(map(by,red));assert any(q.degree()==h for q,h in zip(vv,og));h=vv[0]
   for q in vv[1:]:h=h.gcd(q)
   if not h.degree():val=joint(K,vv[0],vv,p)
   else:
    assert gs,(p,j,n.degree(),sf.degree(),h.degree());co,mm0,i0=gs[0];gg=by(co);J=PP.zero()
    for a in reversed(mm0):J=(J*gg+er(a))%h
    assert h.gcd(J).degree()==0,(p,j,n.degree(),sf.degree(),h.degree(),h.gcd(J).degree());val=unit(K,h,J,p)
   vals.append((sf,val))
  out.append((tag,*crt(n,vals,p)));print('middle full fixed and saturated fourth',p,j,n.degree(),og,[(b[2]) for b in gs],flush=True)
 return out
if __name__=='__main__':
 for p in (65537,65521):print('complete middle regular reflected proof',p,len(midall(p)),flush=True)
