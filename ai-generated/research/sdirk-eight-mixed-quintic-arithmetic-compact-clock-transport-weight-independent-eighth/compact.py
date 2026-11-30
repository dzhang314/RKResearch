from boundary67 import run as boundary,fourth
from tangent23 import tangent
from fourthbound import physical,rank,sources,originals,fv,spec,uni,NP,f,sha256
from compact_receipts import keep
p,v,u=114689,55626,13970
def evalp(q):return uni(spec(q,p,v,u,True),p)
def revint(q):return NP(list(reversed([int(a)%p for a in q.coeffs()])),p)
def support(PP):
 return support_from_reconstructed(*[spec(a,p,v,u,True) for a in PP])
def support_from_reconstructed(AA,BB):
 assert AA.degrees()==(140,41) and BB.degrees()==(176,68);H=uni(AA.resultant(BB,1),p)
 assert H.degree()==16669 and int(H[0])==54487 and int(H.leading_coefficient())==70551
 def lc_s(a):
  n=a.degrees()[1];d=a.to_dict();return NP([int(d.get((i,n),0)) for i in range(a.degrees()[0]+1)],p)
 A,B=lc_s(AA),lc_s(BB);keep('fourthInfinity',p,A,B)
 m9,h54,*_=sources();q,J,C,K,P,r39,h78,r90,h180=originals();d,Y,m0,h144,_,_=rank()
 ms=[evalp(m9),evalp(r39),evalp(m0).gcd(revint(h144.numer())),evalp(r90).gcd(revint(h180))]
 nm=NP([1],p);paid=nm
 for i,(z,h,n,e) in enumerate(zip(ms,(h54,h78,h144,h180),(9,39,72,90),(23,1,1,1))):
  rr=revint(h.numer() if hasattr(h,'numer') else h);assert rr.degree()==h.degree() and z.degree()==n and rr.gcd(rr.derivative())==1 and (rr%z).is_zero() and z.gcd(nm)==1;z=z*pow(int(z.leading_coefficient()),-1,p);nm*=z;paid*=z**e
 rem,m=divmod(H,paid);assert m.is_zero() and rem.degree()==16669-(23*9+39+72+90) and rem.gcd(nm)==1
 for j,a in enumerate(ms):keep('paid'+str(j),p,a,rem)
 print('old clock fixed eliminant p=114689 full U degree',H.degree(),'unit endpoints',int(H[0]),int(H.leading_coefficient()),'known diagonal parcels (9^23,39,72,90), remaining',rem.degree(),'finite fourth leadi​ng gcd one',flush=True);return AA,BB,H,rem,nm
def local_tangents(PP):
 from math import comb
 # A single split degree-54 place checks squarefreeness and no vertical tangent in the two original tangent quadratics.
 p,v,u,g=953,707,85,888;d=sources()[5];ds=fv(d,p,v,u,g);ss=sorted(int(a) for a,e in ds.roots() if e==1);assert len(ss)==2 and ds.degree()==2
 for idx,s in enumerate(ss):
  Ts=[]
  for F,m in zip(PP,(4,2)):
   h=spec(F,p,v,u);tall=[]
   for j in range(m+1):
    k=m-j;cc=sum(int(z)*comb(i,k)*comb(l,j)*pow(g,i-k,p)*pow(s,l-j,p) for (i,l),z in h.to_dict().items() if i>=k and l>=j)%p;tall.append(cc)
   Ts.append(NP(tall,p))
  a,b=Ts;assert a.degree()==4 and b.degree()==2 and (a%b).is_zero() and b.gcd(b.derivative())==1;keep('simpleTangent'+str(idx),p,b,b.derivative())
  print('original double-fourth tangent guard',p,s,'degrees 4,2; distinct nonvertical common tangent directions',flush=True)
def canonical():
 pp=physical();boundary(pp);tangent(pp);local_tangents(pp);return support(pp)
