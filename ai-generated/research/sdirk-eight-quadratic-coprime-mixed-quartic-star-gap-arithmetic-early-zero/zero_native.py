from zero_fibers import *
import verify as core
def allrows(p):
 nc=fmpz_mod_poly_ctx(p);mm=lambda q:M([int(a) for a in q.coeffs()],p)
 for i in (4,5):
  H,F,rs,_=apr(i);g0=rs[0]
  for q in rs[1:]:g0=g0.gcd(q)
  ss=[mm(q//g0) for q in rs];assert ss[0].degree()==rs[0].degree()-g0.degree()
  for a in range(1,60):
   W=sum((a**j*q for j,q in enumerate(ss[1:])),M([],p))%ss[0]
   if ss[0].gcd(W)==1:break
  else:raise AssertionError('full grade')
  yield p,'OriginalZero'+str(i)+'Outer',ss[0],W
  if i==5:assert g0.degree()==0;continue
  _,_,guard=zero4()
  for j,(n,m) in enumerate(g0.factor()[1]):
   E=NF(n);parents=[coeffs(q,n,1) for q in (H,*F)];h=E.mon(parents[0])
   for f in parents[1:]:h=E.gcd(h,f)
   assert len(h)==2;unique=-h[0];cl=None
   for lab,G in guard:
    gc=E.gcd(h,coeffs(G,n,1))
    if len(gc)==2:cl=lab;break
   assert cl is not None;nn=mm(n);assert nn.degree()==n.degree();nq=[quo(E,f,h) if len(E.tr(list(f)))>0 else [] for f in parents];co=coeffs(dict(guard)[cl],n,1)
   sfld=U(n);vy=U([])
   for a in reversed(co):vy=(vy*unique+a)%sfld
   assert not vy;ru=M([int(y.p)*pow(int(y.q),-1,p)%p for y in unique.coeffs()],p);values=[]
   for sf,ex in nn.factor()[1]:
    K=fq_default_ctx(modulus=nc([int(a) for a in sf.coeffs()]));PC=fq_default_poly_ctx(K);er=lambda x:K([int(a) for a in (x%sf).coeffs()]);rq=lambda x:M([int(y.p)*pow(int(y.q),-1,p)%p for y in x.coeffs()],p);by=lambda z:PC([er(rq(x)) for x in z]);qs=[by(z) for z in nq];g=qs[0]
    for f in qs[1:]:g=g.gcd(f)
    assert not g.degree() and qs[0].degree()==2;assert by(co)(er(ru))==K.zero();values.append((sf,joint(K,qs[0],qs[1:],p)))
   yield p,'ZeroFourthT'+str(j)+'W'+str(n.degree()),*crt(n,values,p)
part='arithmeticearlyzero';core.MODS[part]='SDIRK8CoprimeQuarticStarGapArithmeticEarlyZero'
def rows(_,alt=False):yield from allrows(65537 if alt else 3001)
core.rows=rows
if __name__=='__main__':os.environ['RK8_PART']=part;core.main()
