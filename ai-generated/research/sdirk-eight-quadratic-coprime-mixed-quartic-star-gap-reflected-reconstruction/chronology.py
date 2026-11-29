from projectors import *
@lru_cache(None)
def sixth():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();X=y;U=ev(H,1,y);ha=ev(U,0,A);hb=ev(U,0,B);V=rv(E*(X-s));pp=rv(e*ev(V,0,Y));pn=rv(pp*U+(-z-e*ev(U,0,Y))*V);p0,p1,p2,p3=[op(pn,0,j) for j in range(4)];by=lambda q,x:rv(ev(q,0,x))
 def ip(za,zb):return rv(((B-X)*za+(X-A)*zb)*inv(B-A))
 ell=ip(by(L,A)*inv(ha),by(L,B)*inv(hb));lt=ip(rv((A**3+A-1-A**4/4)*inv(ha)),rv((B**3+B-1-B**4/4)*inv(hb)));m0=s-1-2*H;m1=s*s/2-s-2*H;ka=rv((B*m0-m1)*inv(B-A));kb=rv(m0-ka)
 dl=rv(by(L,s)-by(ell,s)*H);Ra=rv(ka*ha+kb*hb);Rt=rv(2*H+s**3+ka*A**3+kb*B**3-s**4/4-by(lt,s)*H);K=rv(T*L-ell*D*S);ht=rv(D*S);aa=rv(dl*ht+Ra*K);tt=rv(dl*by(lt,X)*ht+Rt*K)
 f=rv(pp*aa-((p0*X+p1*X*X/2+p2*X**3/3+p3*X**4/4-pn)*T*dl+p2*2*ht*dl/3+p3*tt-2*ht*by(pn,I)*dl+pp*ht*dl))
 q=div(f,rv(V*(X-Y)));out=scalar(div(q,rv((s-Y)*ev(E,0,Y)*bs[0]*H*ev(E,0,s)**2)));assert out.degrees()[:3]==(2,8,14);return out
@lru_cache(None)
def placement(i):
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();zz,W,f=early(i);r=rv(W.resultant(sixth(),0));g0=r.gcd(op(T,0,2));r=div(r,g0);g1=r.gcd(S.resultant(T,0));r=scalar(div(r,g1));assert (g0.degrees()[1:3],g1.degrees()[1:3],r.degrees()[1:3])==((3,6),(15,24),{2:(66,94),3:(66,94),4:(62,94),5:(56,86)}[i])
 return [*mirror(i)[1:],r]
def charpol(G,F,tag):
 path=cache('guard-'+tag+'.gz');a,b=map(dz,(F,G));m,n=len(a)-1,len(b)-1;de=max(q.degree() for q in a)*n+max(q.degree() for q in b)*m;st=-de//2;gp=ctx.from_dict({(0,j,i,0,0):int(z) for i,c in enumerate(b) for j,z in enumerate(c.coeffs()) if z})
 if path.exists():
  with gzip.open(path,'rb') as w:return gp,[Z(z) for z in pickle.load(w)]
 rows=[]
 for i in range(st,st+de+2):
  f,g0=Z([z(i) for z in a]),Z([z(i) for z in b]);vs=[int(ures(f,g0-j,m,n)) for j in range(m+2)];w=recon(vs[:-1],0);assert w(m+1)==vs[-1];rows.append([int(w[j]) for j in range(m+1)])
 cs=[recon(list(q[:-1]),st) for q in zip(*rows)];assert [int(z(st+de+1)) for z in cs]==rows[-1]
 with gzip.open(path,'wb') as w:pickle.dump([[int(a) for a in z.coeffs()] for z in cs],w)
 print('integral guard characteristic polynomial',tag,m,de,flush=True);return gp,cs
def fqres(K,a,b):
 if a.is_zero() or b.is_zero():return K.zero()
 z=K.one()
 while b.degree()>0:
  m,n=a.degree(),b.degree()
  if m<n:
   if m*n%2:z=-z
   a,b=b,a;continue
  r=a%b
  if r.is_zero():return K.zero()
  if m*n%2:z=-z
  z*=b.leading_coefficient()**(m-r.degree());a,b=b,r
 return z*b[0]**a.degree()
def unit(K,f,z,p):
 assert f.degree()>0 and f.gcd(z).degree()==0;return int(fqres(K,f,z).norm())%p
def joint(K,f,ps,p):
 for i in range(1,100):
  z=sum((i**j*r for j,r in enumerate(ps)),f.context().zero())
  if f.gcd(z).degree()==0:return unit(K,f,z,p)
 raise ValueError('no deterministic low-height selector')
def crt(n,vals,p):
 a=M([int(z) for z in n.coeffs()],p);w=M([],p)
 for f,z in vals:
  h=a//f;d,v,_=h.xgcd(f);assert d==1 and z;w=(w+h*v*z)%a
 assert a.gcd(w)==1;return a,w
def oldg(q,n):
 ds=q.to_dict();assert not any(x or v or w for x,j,k,v,w in ds);return [U([ds.get((0,j,k,0,0),0) for j in range(1+q.degrees()[1])])%U(n) for k in range(1+q.degrees()[2])]
def ogdeg(q,n):return next((j for j,v in reversed(list(enumerate(oldg(q,n)))) if v),-1)
gd={1:'FC',13:'tY',14:'tAB',15:'ts',17:'B0',18:'St',19:'z',23:'z',24:'B0',25:'B1',27:'B1'}
@lru_cache(None)
def sat_ref(ref,ns):
 n=Z(list(ns));lab=gd[ref];G,cs=charpol(prim_guard(None,lab),H0(),lab);k=next((i for i,z in enumerate(cs) if U(z)%U(n)),None);assert k and k>0;return G,k,cs
def maincheck(case,i,p,V):
 from collections import Counter
 alln=sectors(case);refn=sectors('fourth');h=H0();parents=[h,*placement(i)] if case=='fourth' else [h,*universal()[1:],*placement(i)];rs=[modproj(h,q,p,V,case+str(i)+'p'+str(j)) for j,q in enumerate(parents[1:])];red=[modp(q,p,V)[0] for q in parents];P0=fmpz_mod_poly_ctx(p);rows=[];toc=lambda q:M([int(a) for a in q.coeffs()],p)
 for ix,(n,m) in enumerate(alln):
  ns=toc(n);assert ns.degree()==n.degree();tag='S'+str(i)+('Plus' if V>=0 else 'Minus')+'N'+str(ix)+'W'+str(n.degree());ref=next((j for j,(w,_) in enumerate(refn) if w==n),-1);cut=next((j for j,r in enumerate(rs) if ns.gcd(r)==1),None)
  if cut is not None:rows.append((tag,ns,rs[cut]%ns));print('pure fourth projector removes whole original factor',case,i,V,p,ix,n.degree(),m,cut+1,flush=True);continue
  assert ref>=0,(ix,n.degree())
  if ref in (21,22,28):
   lab={21:'sY',22:'YAB',28:'H'}[ref];assert not oldg(prim_guard(None,lab),n)[0];print('original fourth collision/amplitude',case,i,p,ix,ref,lab,flush=True);continue
  assert ref in gd or ref in (20,26),(case,i,ix,n.degree());G,k,cs=sat_ref(ref,tuple(int(a) for a in n.coeffs())) if ref in gd else (None,None,None);mm=[toc(c) for c in cs[k:]] if cs else [];Gr=modp(G,p,0)[0] if G is not None else []
  ratpars=parents[:2] if case=='fourth' else parents[:3];grades=[ogdeg(z,n) for z in ratpars];vals=[];cnt=Counter()
  for sf,ex in ns.factor()[1]:
   K=fq_default_ctx(modulus=P0([int(z) for z in sf.coeffs()]));PC=fq_default_poly_ctx(K);er=lambda z:K([int(a) for a in (z%sf).coeffs()]);poly=lambda z:PC([er(q) for q in z]);hs=list(map(poly,red));assert any(q.degree()==d for q,d in zip(hs,grades)),('height escape',case,i,ix,grades);hh=hs[0]
   for r in hs[1:]:hh=hh.gcd(r)
   if not hh.degree():v0=joint(K,next(q for q in hs if q.degree()>0),hs,p);cnt['unit']+=1
   else:
    assert G is not None,('missing guard',case,i,ix,n.degree());gg=poly(Gr);J=PC.zero()
    for c in reversed(mm):J=(J*gg+er(c))%hh
    assert hh.gcd(J).degree()==0,(case,i,V,p,ix,n.degree(),ref,k,hh.degree(),hh.gcd(J).degree());v0=unit(K,hh,J,p);cnt[gd[ref]]+=1
   vals.append((sf,v0))
  rows.append((tag,*crt(n,vals,p)));print('every residual height bounded by original degree and saturated over original factor',case,i,V,p,ix,n.degree(),m,ref,grades,k,cnt,flush=True)
 return rows
if __name__=='__main__':
 from sympy import sqrt_mod
 case=os.environ.get('RK8_CASE','fourth')
 for p in (65537,65521):
  for i in ([4] if case=='fourth' else [2,5]):
   for V in ([int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))] if i==2 else [0]):
    n=len(maincheck(case,i,p,V));print('completed regular placement',case,i,V,p,n,flush=True)
