from sixrigid import *
from field_utils import quo,source_guards
@lru_cache(None)
def parts(i):
 Q,U,_=sm();P=wp(i)
 if i==2:P=scalar(rv(P*conj(P,3)))
 pr=proj(U,P,'arithCubicSix'+('23' if i==2 else str(i)));ss=pr.factor()[1]
 print('true full joint sixth fourth spectrum',i,pr.degree(),[(n.degree(),m) for n,m in ss],flush=True);return Q,U,P,ss
def pack(p,i):
 Q,U,P,ss=parts(i);mm=lambda z:M([int(a) for a in z.coeffs()],p);G=save_pair(0);sec=modproj(U,G,p,0,'sixthCubicAr0');m0,m1=[op(Q,0,j) for j in (0,1)];A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();SG=source_guards();SG.update({'sY':s-Y,'E(s)':ev(E,0,s),'E(Y)':ev(E,0,Y),'H':H,'resST':S.resultant(T,0),'M1':m1,'r=s':m0+m1*s,'r=Y':m0+m1*Y,'r=t':m0+m1*g,'r=AB':rv((m0+m1*A)*(m0+m1*B))})
 pc=fmpz_mod_poly_ctx(p);gp={l:modp(x,p,0)[0] for l,x in SG.items()};raw=[modp(q,p,0)[0] for q in (U,P,G)];out=[]
 for j,(n,m) in enumerate(ss):
  nn=mm(n);assert nn.degree()==n.degree();tag='CubicSixS'+str(i)+'N'+str(j)+'W'+str(n.degree())
  if nn.gcd(sec)==1:
   out.append((tag,nn,sec%nn));print('pure fourth cut',i,p,j,n.degree(),flush=True);continue
  small=[];E0=NF(n)
  for lab,gx in SG.items():
   if lab in ('Ht','Wt'):continue
   if gx.degrees()[2]<=0 and not oldg(gx,n)[0]:small.append(lab)
  if small:print('exact forbidden entire fourth',i,p,j,n.degree(),small,flush=True);continue
  a=E0.tr(oldg(U,n));b=E0.tr(oldg(P,n));w=E0.mon(a if a else b);assert w,('both primary zero',i,j,n.degree());d0=len(w)-1;cuts=[]
  # Only a heuristic for the choice of original guard. Every division is performed over Q[s]/n before there is an exclusion.
  keep=set()
  for sf,ex in nn.factor()[1]:
   K=fq_default_ctx(modulus=pc([int(x) for x in sf.coeffs()]));PC=fq_default_poly_ctx(K);er=lambda z:K([int(x) for x in (z%sf).coeffs()]);by=lambda z:PC([er(c) for c in z]);h=by(raw[0])
   for v0 in raw[1:]:h=h.gcd(by(v0))
   hh=h//h.gcd(h.derivative()) if h.degree()>0 else h
   for lab in sorted(gp,key=lambda lab:SG[lab].degrees()[2]):
    if not hh.degree():break
    q0=by(gp[lab])
    if not q0.degree()>0:continue
    g0=hh.gcd(q0)
    if g0.degree()>0:keep.add(lab);hh=hh//g0
  for lab in sorted(keep,key=lambda lab:SG[lab].degrees()[2]):
   if lab in ('Ht','Wt') or len(w)<=1:continue
   gx=SG[lab];g0=E0.gcd(w,oldg(gx,n))
   while len(g0)>1:cuts.append((lab,len(g0)-1));w=quo(E0,w,g0);g0=E0.gcd(w,oldg(gx,n))
  print('exact original finite cubic-sixth height boundary',i,p,j,n.degree(),len(a)-1,len(b)-1,d0,cuts,'kept',len(w)-1,flush=True)
  if len(w)<=1:continue
  w=[M([int(x.p)*pow(int(x.q),-1,p)%p for x in v.coeffs()],p) for v in w];vals=[]
  for sf,ex in nn.factor()[1]:
   K=fq_default_ctx(modulus=pc([int(x) for x in sf.coeffs()]));PC=fq_default_poly_ctx(K);er=lambda z:K([int(x) for x in (z%sf).coeffs()]);by=lambda z:PC([er(c) for c in z]);h=by(w);args=[by(rr) for rr in raw];assert h.degree()==len(w)-1
   q=h
   for rr in args:q=q.gcd(rr)
   assert not q.degree(),(i,p,j,n.degree(),sf.degree(),q.degree());vals.append((sf,joint(K,h,args,p)))
  out.append((tag,*crt(n,vals,p)))
 return out
if __name__=='__main__':
 for p in (65537,65521):
  for i in (4,5,2):print('cubic-sixth bound/closure',p,i,len(pack(p,i)),flush=True)
