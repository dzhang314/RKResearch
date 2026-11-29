"""Original remaining star-gap early silence placements. Every literal specialization checked separately."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-arithmetic-fifth-excluded'))
from whole_fifth import *
from direct_tangent import go as direct_weight
from conjugate_bounds import norm_front
def fparts(q):return [dz(op(q,3,k)) for k in range(q.degrees()[3]+1) if op(q,3,k)]
def center19(i,n):
 gu[19]=('z','Wt');pp=cache('arith-real-source-center19.gz')
 if not pp.exists():install(19)
 gs=source_guards();tau=-getcenter(19,n,gs)[0];install(19)
 direct_regular(i,n,tau,2,8)
 print('already-divided true planes at original z=Wt=0 center',i,n.degree(),2,8,flush=True)
 return (19,n,tau,2,16)
def derivatives(seg,ff,G,i):
 n=sectors('fourth')[seg][0];E0=NF(n);A,B,H,C,L,Y,E,D,e,z,*_=head();hs=[];v=[];w=[]
 if seg in (21,22,23):
  h=E0.mon(oldg(z,n));assert len(h)==5 and len(E0.gcd(h,[j*x for j,x in enumerate(h) if j]))==1;hs=[h];v=[2];w=[8]
  if seg==21:
   lin=[U([1]),U([1])];assert len(E0.gcd(h,lin))==1;hs.append(lin);v.append(6);w.append(2)
 else:
  hs=group(E0,n);v=[0,0,4] if i==4 else [2,2,6];w=[8,1,16]
 for f in ff:
  a=list(check(f,hs,v,E0,'original sixth coefficient'));assert a==v,(i,seg,a,v)
 a=list(check(G,hs,w,E0,'original shared rear'));assert a==w
 tot=sum((len(h)-1)*j*k for h,j,k in zip(hs,v,w));print('finite complete true neighborhood lower',i,seg,n.degree(),tot,flush=True);return n,hs,v,tot
def parts23(i,n,hs,m,p,V):
 F=placement(i)[-1];G=save_pair(0);mf,mg=[modp(q,p,V)[0] for q in (F,G)];ns=pcent(U(n),p);Q=fmpz_mod_poly_ctx(p);vals=[]
 for sf,x0 in ns.factor()[1]:
  E0=fq_default_ctx(modulus=Q([int(a) for a in sf.coeffs()]));cc=fq_default_poly_ctx(E0);er=lambda a:E0([int(x) for x in (a%sf).coeffs()]);pol=lambda rr:cc([er(a) for a in rr]);f,g=map(pol,(mf,mg));assert f.degree()==len(mf)-1 and g.degree()==len(mg)-1;hh=pol([pcent(a,p) for a in hs[0]]);assert hh.degree()==4 and not f%(hh**m[0]);rr=f//(hh**m[0]);assert rr.gcd(g).degree()==0;vals.append((sf,unit(E0,rr,g,p)))
 print('whole original quartic bad-z height removed before testing all remaining terminals',i,n.degree(),p,V,flush=True);return crt(n,vals,p)
def base(i):
 F=placement(i)[-1];G=save_pair(0);ff=fparts(F);gg=dz(G);S=sectors('fourth');gs=source_guards();src=scources(i,[25,27,24,13,14,15,17,1]);ix=next(k for k,x in enumerate(src) if x[0]==1);idx,n,rt,m,e=src[ix];assert Local(n,rt).valuation(G,1)>=1 and m>=2;src[ix]=(idx,n,rt,m,2);src.append(ffcenter18(S[18][0],i));src.append(center19(i,S[19][0]));ix=next(k for k,x in enumerate(src) if x[0]==24);idx,n,rt,m,e=src[ix];_,g2=run(i);f2=direct_weight(i);assert m==2 and e==26 and f2>=4 and g2>=19;src[ix]=(idx,n,rt,m,38)
 from sympy import sqrt_mod
 # strict-transform orders subtract first orders exactly; upper from nonzero t-Hasse derivative in each base sign.
 for V in ([int(sqrt_mod(2,65537)),-int(sqrt_mod(2,65537))] if i==2 else [0]):
  dzF=modp(F,65537,V)[0];dzG=modp(G,65537,V)[0]
  for sf,_ in pcent(U(n),65537).factor()[1]:
   K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(65537)([int(a) for a in sf.coeffs()]));pc=fq_default_poly_ctx(K);er=lambda a:K([int(z) for z in (a%sf).coeffs()]);tr=er(pcent(rt,65537))
   for ar,v in ((dzF,2),(dzG,13)):
    pol=pc([er(a) for a in ar])
    for j in range(v):assert pol(tr).is_zero();pol=pol.derivative()
    assert not pol(tr).is_zero()
 unc={}
 Fn=dz(norm_front()[1]) if i==2 else ff[0];nn=2 if i==2 else 1
 for k,target in ((20,40),(26,114)):
  n=S[k][0];e=local(Fn,gg,n,None,75);assert e>=nn*target,(i,k,e);unc[k]=(n,None,None,target);print('norm/nonliteral contact at finite fourth and infinite terminal',i,k,e,nn,flush=True)
 for k in (21,22,23,28):unc[k]=derivatives(k,ff,gg,i)
 return src,unc
def final_other(i,src,unc,p,V):
 F=placement(i)[-1];G=save_pair(0);mf,mg=[modp(q,p,V)[0] for q in (F,G)];mp,hs=projected(i,V,p);basecap,rows=test(i,src,p,V)
 for k,n,tau,m,e in src:assert not mp%(pcent(U(n),p)**e);mp//=pcent(U(n),p)**e
 for k,(n,hh,m,e) in unc.items():
  if k in (20,26):
   rr=fparts(F);fdeg=max(next((j for j,z in reversed(list(enumerate(rs))) if U(z)%U(n)),-1) for rs in rr);gr=[fdeg,ogdeg(G,n)];u,z=ptrue(n,mf,mg,gr,p,k);rows.append((f'S{i}R{k}'+('Plus' if V>0 else 'Minus' if V<0 else ''),u,z))
  if k==23:
   u,z=parts23(i,n,hh,m,p,V);rows.append((f'S{i}R23'+('Plus' if V>0 else 'Minus' if V<0 else ''),u,z))
  if k==21:assert not oldg(source_guards()['ts']-source_guards()['tY'],n)[0]
  if k==22:assert not oldg(ev(head()[6],0,head()[5]),n)[0]
  if k==28:assert not oldg(head()[2],n)[0]
  ns=pcent(U(n),p);assert ns.degree()==n.degree() and not mp%(ns**e);mp//=ns**e
  if k in (20,26):
   raw,_=projected(i,V,p);assert not raw%(ns**e) and (raw//(ns**e)).gcd(ns).degree()==0 and ns.gcd(ns.derivative()).degree()==0 # e at EVERY component of the UNMODIFIED primary, needed to separate conjugate norm multiplicities.
 raw,_=projected(i,V,p);hh=raw
 for q in hs:hh=hh.gcd(q)
 for k,n in [(q[0],q[1]) for q in src]+[(j,v0[0]) for j,v0 in unc.items()]:
  bb=pcent(U(n),p);z=mp%bb;assert bb.gcd(z)==1;tag=f'S{i}ResidualR{k}'+('Plus' if V>0 else 'Minus' if V<0 else '');rows.append((tag,bb,z));jj=hh.gcd(bb);powers=[]
  while jj.degree()>0:powers.append(jj.degree());hh//=jj;jj=hh.gcd(bb)
  print('all raw common degrees on verified residual support',i,V,p,k,n.degree(),len(powers),sorted(set(powers)),flush=True)
 assert hh.degree()==0
 h=mp
 for q in hs:h=h.gcd(q)
 assert h.degree()==0
 print('complete remaining original physical placement test',i,p,V,'unpaid common degree',h.degree(),flush=True);return h,rows
if __name__=='__main__':
 from sympy import sqrt_mod
 i=int(os.environ.get('RK8_SITE','4'));src,unc=base(i)
 for p in (65537,65521):
  for V in ([int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))] if i==2 else [0]):final_other(i,src,unc,p,V)
