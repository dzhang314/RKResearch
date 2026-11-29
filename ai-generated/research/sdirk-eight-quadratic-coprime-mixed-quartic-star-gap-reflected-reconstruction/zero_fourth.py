"""True zero fourth amplitude on the physically fourth-silent reflected star-gap.
No regular H or cubic denominator is presumed here."""
from rank_loss import *
@lru_cache(None)
def zero4():
 A,B,H,C,L,Y,E,V,D0,e,z,et,zt=inputs();hh=scalar(H);assert op(hh,1,3)==1
 rd=lambda q:rv(rv(q)%hh);ex=lambda q,b:div(q,b)
 def dvy(q,b):
  qu,rem=divmod(q,b);assert not rd(rem) and rd(qu*b-q)==0;return rd(qu)
 def flip(q):
  ds={k[3] for k in q.to_dict()};assert len(ds)<=1;return rd(q*v/2) if ds=={1} else q
 Q=rd(ev(L,0,s)*C-ev(C,0,s)*L);ha=ev(H,1,A);hb=ev(H,1,B);ll=rd(((B-y)*ev(Q,0,A)*inv(ha)+(y-A)*ev(Q,0,B)*inv(hb))*inv(B-A));T=rd(z*ev(E,0,Y)*ll+(-e*ev(Q,0,Y)-z*ev(ll,0,Y))*E)
 pegs=[A,B,Y,g];Sx=[rd(ev(Q,0,i)) for i in pegs];mul=lambda xs:funprod(xs,rd);vd=mul([b-a for j,a in enumerate(pegs) for b in pegs[j+1:]]);mass=mul(Sx);node=mul([y-i for i in pegs]);base=rd(T*T*L);R0=O
 for j,(a,aa) in enumerate(zip(pegs,Sx)):
  js=[k for k in range(4) if k!=j];co=mul([pegs[k2]-pegs[k1] for i,k1 in enumerate(js) for k2 in js[i+1:]]);num=mul([Sx[k] for k in js]);b=rd((-1)**(3-j)*co*num*ev(base,0,a));R0=rd(R0-b*mul([y-pegs[k] for k in js]))
 W=dvy(rd(vd*mass*base+Q*R0),node);qb=dvy(Q,y-s);u=y;c=g-u;k=1+2*u-u*u;F=dvy(rd(ev(qb,0,c)*ev(T,0,g)-k*ev(qb,0,g)*ev(T,0,c)),u)
 K=rd(ev(W,0,g-1+y));f=rd(ev(F,0,1+y));p0,p1,p2,p3=[op(f,0,j) for j in range(4)];A0,B0,C0,D,E0=[op(K,0,j) for j in (4,3,2,1,0)]
 fs=[scalar(flip(rd(q))) for q in (p3*p0-p2*p1,p3*D-p1*B0,p2*D-p0*B0,A0*p1*p1-C0*p1*p3+E0*p3*p3,A0*p0*p0-C0*p0*p2+E0*p2*p2)];print('true fourth zero, original normalized shape/T/missing ordinary quartic, reflected parents',Q.degrees(),T.degrees(),W.degrees(),F.degrees(),[q.degrees()[2] for q in fs],flush=True)
 gs=[('t+1',g+1),('tAB',ev(E,0,g)),('ts',g-s),('tY',g-Y),('sY',s-Y),('sAB',ev(E,0,s)),('YAB',ev(E,0,Y)),('e',e),('z',z),('C4',ev(C,0,s)),('L4',ev(L,0,s)),('SaSb',ev(Q,0,A)*ev(Q,0,B)),('SY',ev(Q,0,Y)),('St',ev(Q,0,g)),('lcT',op(T,0,2)),('gcdST',Q.resultant(T,0))]
 return hh,fs,[(l,scalar(flip(rd(q)))) for l,q in gs]
def funprod(xs,rd):
 o=I
 for q in xs:o=rd(o*q)
 return o
def ut(q):
 assert (not q or q.degrees()[0]==q.degrees()[1]==q.degrees()[3]==q.degrees()[4]==0);return U([q.to_dict().get((0,0,i,0,0),0) for i in range(1+q.degrees()[2])])
@lru_cache(None)
def fixed_zero():
 hh,fs,gs=zero4();rs=[ut(hh.resultant(q,1)) for q in fs];G=rs[0]
 for r in rs[1:]:G=G.gcd(r)
 nlist=G.numer().factor()[1];print('original fourth-zero exact height norm degrees, full gcd and irreducibles', [r.degree() for r in rs],G.degree(),[(n.degree(),m) for n,m in nlist],flush=True)
 gr=[]
 for lab,q in gs:
  c=hh.resultant(q-y,1);gr.append((lab,q,[ut(op(c,0,j)) for j in range(4)]))
 return hh,fs,nlist,gr
def zrows(p):
 from collections import Counter
 hh,fs,ns,gs=fixed_zero();r0=lambda q:M([int(a.p)*pow(int(a.q),-1,p)%p for a in U(q).coeffs()],p);P0=fmpz_mod_poly_ctx(p);data=[]
 if not ns:
  rs=[ut(hh.resultant(q,1)).numer() for q in fs];rs=[q//q.content() for q in rs];assert rs[0].gcd(rs[1]).degree()==0;R0=[r0(q) for q in rs];assert R0[0].degree()==105
  for v1 in range(1,100):
   z=sum((v1**k*x for k,x in enumerate(R0[1:])),M([],p))%R0[0]
   if R0[0].gcd(z)==1:return [('CompleteZeroFourth',R0[0],z)]
  raise ValueError('could not pack full original norm gcd')
 for j,(n,m) in enumerate(ns):
  nn=r0(n);assert nn.degree()==n.degree();true=[]
  for l,q,cs in gs:
   co=[a%U(n) for a in cs];k=next((i for i,z in enumerate(co) if z),None)
   if k is not None and k>0:true.append((l,q,[r0(a) for a in co[k:]],k))
  vals=[];reports=Counter()
  for sf,ex in nn.factor()[1]:
   K=fq_default_ctx(modulus=P0([int(z) for z in sf.coeffs()]));P=fq_default_poly_ctx(K);er=lambda z:K([int(a) for a in (z%sf).coeffs()]);t=er(M([0,1],p))
   def stage(q):
    dd=q.to_dict();co=[K.zero()]*(q.degrees()[1]+1)
    for (ix,j,k,v,w),a in dd.items():
     assert not(ix or v or w);co[j]+=K(int(a.p)*pow(int(a.q),-1,p)%p)*t**k
    return P(co)
   out=[stage(q) for q in (hh,*fs)];assert out[0].degree()==3;h=out[0]
   for q in out[1:]:h=h.gcd(q)
   if not h.degree():val=joint(K,out[0],out[1:],p);reports['already unit']+=1
   else:
    for lab,q,cs,k in true:
     x=stage(q);b=P.zero()
     for a in reversed(cs):b=(b*x+er(a))%h
     h0=h;h=h.gcd(b)
     if not h.degree():val=unit(K,h0,b,p);reports[lab+str(k)]+=1;break
    assert not h.degree(),(p,n.degree(),sf.degree(),h.degree(),[(a,d) for a,_,_,d in true])
   vals.append((sf,val))
  data.append(('Zero4D'+str(j)+'W'+str(n.degree()),*crt(n,vals,p)));print('all fourth-zero height places, original formal guard cuts',p,j,n.degree(),m,reports,flush=True)
 return data
if __name__=='__main__':
 for p in (3001,65537):print('full actual fourth zero reflected closed',p,len(zrows(p)),flush=True)
