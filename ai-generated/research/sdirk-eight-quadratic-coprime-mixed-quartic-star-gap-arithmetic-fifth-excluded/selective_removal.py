"""Remove only genuine local center lengths from a full-degree primary. Reject physical heights by independent guarded saturation."""
from source_orders import *
def pcent(a,p):
 return M([int(x.p)*pow(int(x.q),-1,p)%p for x in a],p)
def scources(i,idxs):
 S=sectors('fourth');qs=srcfacts(i);out=[];gs=source_guards()
 for k in idxs:
  n=S[k][0];rc=getcenter(k,n,gs);assert len(rc)==2;root=-rc[0]
  E=NF(n)
  for lab in gu[k]:
   gg=oldg(gs[lab],n);vv=U([])
   for a in reversed(gg):vv=E.mul(vv,root)+a
   assert not vv
  lc=Local(n,root);a,b,x,y,h,r,t,v=orders=[lc.valuation(z,8) for z in qs];assert max(orders)<9
  # In these certificates the two paid sixth factors carry no field-sign dependence at all.
  assert all(not z[3] for q in qs[2:4] for z in q.to_dict())
  m=2*a+4*b-x-y;l=max(0,5*h+3*r-2*t-v)
  print('genuine source local certificate',i,k,n.degree(),orders,'orders',m,l,'length lower',m*l,flush=True)
  out.append((k,n,root,m,m*l))
 return out
def projected(i,V,p):
 F=placement(i)[-1];G=save_pair(0);mp=modproj(F,G,p,V,'arithEarlySixth'+str(i))
 withs=[]
 for j in range(3):
  with gzip.open(cache('diagnostic-arithEarly'+str(i)+'co'+str(j)+(('v'+str(V)) if V else '')+'-'+str(p)+'.gz'),'rb') as io:withs.append(M(pickle.load(io),p))
 return mp,withs
def test(i,sources,p,V):
 F=placement(i)[-1];G=save_pair(0);mp,hs=projected(i,V,p);ff,gr=[modp(q,p,V)[0] for q in (F,G)];h=mp
 for q in hs:h=h.gcd(q)
 old=h.degree();cut=[]
 for k,n,root,m,e in sources:
  b=M([int(a) for a in n.coeffs()],p);assert b.degree()==n.degree() and b.gcd(b.derivative())==1;Q=fmpz_mod_poly_ctx(p);vv=[];roots=[];rt=pcent(root,p)
  for sf,j in b.factor()[1]:
   K=fq_default_ctx(modulus=Q([int(a) for a in sf.coeffs()]));PC=fq_default_poly_ctx(K)
   er=lambda q:K([int(a) for a in (q%sf).coeffs()]);poly=lambda rr:PC([er(q) for q in rr]);f,g=poly(ff),poly(gr);assert f.degree()==len(ff)-1 and g.degree()==len(gr)-1
   lin=PC([-er(rt),K.one()]);assert f%(lin**m)==0;rem=f//(lin**m);assert rem.gcd(g).degree()==0,(k,sf,i,rem.gcd(g).degree());rt0=unit(K,rem,g,p);vv.append((sf,rt0));roots.append(sf.degree())
  bb,vals=crt(n,vv,p);cut.append((f'S{i}R{k}' + ('Plus' if V>0 else 'Minus' if V<0 else ''),bb,vals))
  assert mp%(b**e)==0;mp=mp//(b**e)
  print('original forbidden centers removed from full-degree primary',i,p,V,k,n.degree(),'known length',e,'residue components',roots,flush=True)
 h=mp
 for q in hs:h=h.gcd(q)
 print('remaining source-certified joint fourth-terminal upper bound',i,p,V,old,h.degree(),flush=True)
 return h.degree(),cut
if __name__=='__main__':
 from sympy import sqrt_mod
 i=int(os.environ.get('RK8_SITE','5'));ids=list(map(int,os.environ.get('RK8_IDS','25,27,24,13,14,15,17').split(',')));src=scources(i,ids)
 for p in (65537,65521):
  for V in ([int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))] if i==2 else [0]):test(i,src,p,V)
