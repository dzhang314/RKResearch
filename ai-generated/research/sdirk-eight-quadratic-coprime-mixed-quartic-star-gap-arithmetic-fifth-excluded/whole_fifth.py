"""True finite centers with no unguarded height, including sources at t infinity. Fifth arithmetic placement only."""
from rank_tangent import *
from subcenter import install
from direct_tangent import go as direct_weight
from cubic_boundary import group,check
from finite_blowups import transform,compute
def local(f,g,n,root,jet):
 return compute(transform(f,n,root,jet,root is None),transform(g,n,root,jet,root is None),n,jet,jet,0,True)
def direct_regular(i,n,rt,k,l):
 E=NF(n);linear=[-rt,U([1])];K=placement(i)[-1];G=save_pair(0)
 for j in range(1+K.degrees()[3]):
  q=op(K,3,j)
  if q:assert list(check(dz(q),[linear],[k],E,'already proper sixth'))==[k]
 assert list(check(dz(G),[linear],[l],E,'already proper rear'))==[l]
def ffcenter18(n,i=5):
 install(18)
 gs=source_guards();tau=-getcenter(18,n,gs)[0]
 # Res(S,T) does vanish here, and the second paid sixth divisor need not be a unit.
 # Directly test total order of the ALREADY DIVIDED original polynomials. No cancelled source order is assumed.
 direct_regular(i,n,tau,2,6)
 print('already-divided proper sixth and rear Hasse gates at genuine S(t)=T(t)=0 center',i,n.degree(),2,6,flush=True)
 return (18,n,tau,2,12)
def ptrue(n,mf,mg,pr,p,lab):
 ns=pcent(U(n),p);Q=fmpz_mod_poly_ctx(p);vals=[]
 for sf,_ in ns.factor()[1]:
  ef=fq_default_ctx(modulus=Q([int(x) for x in sf.coeffs()]));cc=fq_default_poly_ctx(ef);er=lambda a:ef([int(x) for x in (a%sf).coeffs()]);f,g=(cc([er(a) for a in arr]) for arr in (mf,mg));assert (f.degree()==pr[0] or g.degree()==pr[1]) and f.gcd(g).degree()==0
  vv=unit(ef,f,g,p) if f.degree()>0 else unit(ef,g,f,p);vals.append((sf,vv))
 print('finite terminal original degrees / all residue joint units on terminal-infinity exceptional',lab,n.degree(),pr,p,len(vals),flush=True);return crt(n,vals,p)
def own(i=5):
 F,G=placement(5)[-1],save_pair(0);ff,gg=dz(F),dz(G);S=sectors('fourth');gs=source_guards()
 src=scources(5,[25,27,24,13,14,15,17,1]);k=next(j for j,z in enumerate(src) if z[0]==1);ix,n,rt,m,_=src[k];ee=local(ff,gg,n,rt,14);src[k]=(ix,n,rt,m,ee);src.append(ffcenter18(S[18][0]))
 k=next(j for j,z in enumerate(src) if z[0]==24);idx,n,rt,m,ee=src[k];f2,g2=run(5);f2=max(f2,direct_weight(5)); # Both original first orders are exactly 2,13, by lower certificate and the explicit t derivatives below.
 p=65537;sf=next(q for q,k in pcent(U(n),p).factor()[1] if q.degree()==1);s0=(-int(sf[0])*pow(int(sf[1]),-1,p))%p;t0=int(pcent(rt,p)(s0))
 for q,z in [(F,2),(G,13)]:
  ww=M([int(a(s0)) for a in modp(q,p,0)[0]],p)
  for j in range(z):assert not ww(t0);ww=ww.derivative()
  assert ww(t0)
 add=max(0,f2-2)*max(0,g2-13);src[k]=(idx,n,rt,m,ee+add);print('separate exact contribution from Tt proper transforms',i,idx,ee,add,flush=True)
 c=[(k,S[k][0],local(ff,gg,S[k][0],U([-1]) if k==21 else None,60)) for k in (20,26,21)]
 n=S[28][0];hs=group(NF(n),n);v=list(check(ff,hs,[2,2,4],NF(n),'true sixth'));w=list(check(gg,hs,[8,1,16],NF(n),'true rear'));c.append((28,n,sum((len(h)-1)*m*l for h,m,l in zip(hs,v,w))))
 return src,c
def final(src,c,p):
 F,G=placement(5)[-1],save_pair(0);mp,hs=projected(5,0,p);mf,mg=[modp(q,p,0)[0] for q in (F,G)];parts=[];base,rows=test(5,src,p,0)
 for i,n,rt,m,e in src:mp=mp//(pcent(U(n),p)**e)
 for idx,n,e in c:
  if idx in (20,26):
   grades=[ogdeg(q,n) for q in (F,G)];bb,vals=ptrue(n,mf,mg,grades,p,idx);rows.append(('S5R'+str(idx),bb,vals))
  elif idx==21:assert not oldg(source_guards()['ts']-source_guards()['tY'],n)[0]
  elif idx==28:assert not oldg(head()[2],n)[0]
  b=pcent(U(n),p);assert b.degree()==n.degree() and not mp%(b**e);mp=mp//(b**e);parts.append((idx,n.degree(),e))
 raw,_=projected(5,0,p);hh=raw
 for q in hs:hh=hh.gcd(q)
 for idx,n in [(q[0],q[1]) for q in src]+[(j,z) for j,z,_ in c]:
  bb=pcent(U(n),p);z=mp%bb;assert bb.gcd(z)==1;rows.append(('S5ResidualR'+str(idx),bb,z));jj=hh.gcd(bb);powers=[]
  while jj.degree()>0:powers.append(jj.degree());hh//=jj;jj=hh.gcd(bb)
  print('entire pre-removal common projection assigned only at checked support',p,idx,n.degree(),len(powers),sorted(set(powers)),flush=True)
 assert hh.degree()==0
 h=mp
 for q in hs:h=h.gcd(q)
 assert h.degree()==0
 print('genuine fifth exceptional removals and remaining joint height upper',p,parts,'unpaid residue degree',h.degree(),flush=True);return h,rows
if __name__=='__main__':
 from residue_regular import pres
 for p in (65537,65521):pres(5,p,0)
 src,c=own()
 for p in (65537,65521):final(src,c,p)
