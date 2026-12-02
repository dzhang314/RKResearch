"""Reconstruct the block-linear map of a 13-stage method, then test the original rooted order conditions."""
from base import *
from itertools import combinations
from time import monotonic
def form(F,q,z):
 M=Model(F,q);mu,L=M.mu,M.L;o,e=M.o,M.e;I=7*q;c=3*q;lam=mu(3,L[4]);P2=[z*z-6*z+3,z-6,e];U=mul([-e,-2*e,e],P2);uc=ev(U,c);w=mu(4,U)/lam;Fc=uc/w
 g=mul([-c,e],L[3]);n0=mu(3,g);n1=mu(3,[o]+g);j0=w*mu(3,L[3])-mu(3,U);j1=w*mu(3,[o]+L[3])-mu(3,[o]+U);eta=(j1-4*q*j0)/(n1-4*q*n0);tilt=(j0-n0*eta)/lam;k=[a+b+tilt*v for a,b,v in zip(U,mul([-w-eta*c,eta],L[3]),L[4])];D=mu(2,[o]+k);Y=mu(2,[o,o]+k)
 def affine(S):
  rho=mu(2,mul(S,L[4]))/lam;th=(mu(2,mul(S,g))-rho*n0)/(n1-4*q*n0);return [rho-4*q*th,th]
 def isolated(fun):
  return [Fc*fun(p)-ev(p,c)*fun(L[3])for p in(P2,[o]+P2)]
 es=list(zip(*(isolated(lambda v:mu(3,mul(px,v)))for px in ([e],[o,e],[o,o,e]))));ep=inverse([r[:2]for r in es],[-r[2]for r in es]);E=ep+[e]
 def delta(tt):
  S=[tt,-Y,D];B=affine(S);return isolated(lambda v:mu(2,mul(S,v))-mu(3,mul(B,v)))
 d0=delta(o);d1=delta(e);j=next(i for i in (0,1)if not zero(d1[i]-d0[i]));tau=-d0[j]/(d1[j]-d0[j]);assert all(zero(t)for t in delta(tau));S=[tau,-Y,D];B=affine(S)
 blocks=[Block(F,o),Block(F,-e,2*e),Block(F,P2[0],-P2[1]),Block(F,c),Block(F,E[0],-E[1]),Block(F,tau/D,Y/D)]
 def const(t):return [b.scalar(t)for b in blocks]
 def vals(f):return [b.ev(f)for b in blocks]
 def add(x,y):return [b.add(a,c)for b,a,c in zip(blocks,x,y)]
 def sub(x,y):return [b.sub(a,c)for b,a,c in zip(blocks,x,y)]
 def prod(x,y):return [b.mul(a,c)for b,a,c in zip(blocks,x,y)]
 def scale(x,s):return [b.scale(v,s)for b,v in zip(blocks,x)]
 def tr(x):return sum((b.tr(v)for b,v in zip(blocks,x)),o)
 def dual(x):return flat([b.dual(v)for b,v in zip(blocks,x)])
 def div(x,y):return [b.div(a,c)for b,a,c in zip(blocks,x,y)]
 def X(n=1):return vals([o]*n+[e])
 def residual(bid,j,r,actual,scalar):
  return blocks[bid].read([mu(j,[o]*k+scalar)-tr(prod(prod(r,actual),X(k)))for k in range(blocks[bid].dim)])
 # All vectors are raw coefficient pairs; a paired row is represented by its per-stage density before applying trace.
 def old(psi):
  out=const(o);out[3]=[psi(L[3])/Fc];out[2]=blocks[2].read([psi([o]*k+[e])-out[3][0]*c**k for k in (0,1)]);return out
 R3=old(lambda v:mu(3,mul(E,v)));dd=old(lambda v:mu(2,mul(S,v))-mu(3,mul(B,v)))
 for i in (2,3):R3[i]=blocks[i].div(R3[i],blocks[i].ev(E))
 R2=const(o)
 for i in (2,3):R2[i]=blocks[i].div(blocks[i].add(dd[i],blocks[i].mul(blocks[i].ev(B),R3[i])),blocks[i].ev(S))
 F3=const(o);F3[3]=[Fc];F4=const(o)
 for bid,j,r in ((4,3,R3),(5,2,R2)):
  W=residual(bid,j,r,const(e),[e]);fg=residual(bid,j,r,F3,L[3]);w4=residual(bid,j,r,F4,L[4]);F3[bid]=blocks[bid].div(fg,W);F4[bid]=blocks[bid].div(w4,W);r[bid]=W
  if bid==4:R2[bid]=blocks[bid].div(blocks[bid].mul(blocks[bid].ev(B),W),blocks[bid].ev(S))
 hf=X();lf=vals([I,-e]);lpoly=lambda p:[ev_block(b,v0,p)for b,v0 in zip(blocks,lf)]
 def ev_block(b,v,p):
  a=b.scalar(o)
  for t in reversed(p):a=b.add(b.mul(a,v),b.scalar(t))
  return a
 V=scale(sub(prod(lpoly(L[2]),R3),prod(lpoly(L[3]),R2)),3);G4=sub(F4,vals(L[4]));cols=[V,prod(lf,V),prod(lf,prod(lf,V)),prod(G4,sub(prod(sub(lf,const(4*e)),R2),scale(R3,3)))];rhs=scale(prod(G4,prod(lf,R2)),-4);ka=inverse(list(zip(*[flat(v)for v in cols])),flat(rhs))[-1]
 ga=scale(prod(lf,add(scale(lpoly(L[2]),2),const(ka))),2);Tt=add(scale(prod(lf,R2),4),scale(sub(prod(sub(lf,const(4*e)),R2),scale(R3,3)),ka));b0=const(o)
 for i in range(1,6):b0[i]=blocks[i].div(Tt[i],ga[i])
 signedP=[I*I-2*I+ka-1,2-2*I,e];blocks.extend((Block(F,signedP[0],-signedP[1]),Block(F,I)))
 for vv in(R2,R3,F4,F3,b0):vv.extend([b.scalar(o)for b in blocks[6:]])
 for i in (6,7):F3[i]=blocks[i].ev(L[3])
 def terminal(fe,mdl):
  rs=[mu(0,[o]*i+mdl)-tr(prod(X(i),prod(b0,fe)))for i in range(3)]
  pin=ev(signedP,I);vs=(signedP[0]*rs[0]+signedP[1]*rs[1]+rs[2])/pin
  return blocks[6].read([rs[0]-vs,rs[1]-I*vs]),[vs]
 ws=terminal(const(e),[e]);fg=terminal(F4,L[4])
 for i in(0,1):
  b0[6+i]=ws[i];F4[6+i]=blocks[6+i].div(fg[i],ws[i])
 def cardinal(j,ids):
  n=sum(blocks[i].dim for i in ids);Q=[flat([blocks[i].dual(X(k)[i])for i in ids])for k in range(n)];v=inverse(Q,M.mm[j][:n]);acc=const(o)
  for i in ids:acc[i],v=v[:blocks[i].dim],v[blocks[i].dim:]
  return acc
 R4=cardinal(4,(1,2,3));R5=cardinal(5,(1,2));R6=cardinal(6,(1,));R7=const(o);R7[0]=[lam]
 # Six true early columns determine all incoming rows up to the fourth block.
 hf=X();lf=vals([I,-e]);src=const(o);src[0]=[e];F2=add(vals(L[2]),scale(src,e/2));G3=sub(F3,vals(L[3]))
 ins=[const(e),hf,F2,F3,src,prod(hf,F2)]
 outs=[hf,F2,F3,F4,add(scale(G3,3*e/2),src),scale(add(F4,scale(prod(hf,F3),2)),e/3)]
 N=[[o]*13 for _ in range(13)];r=1
 for j in range(1,5):
  br=blocks[j].dim
  for ii in range(br):
   row=inverse([flat(v[:j])for v in ins],[v[j][ii]for v in outs]);N[r+ii][:r]=row
  r+=br
 assert r==8
 # Five genuine late test functionals recover the five remaining coefficient rows, column by column.
 R1=prod(b0,lf);ds=sub(R2,prod(lpoly(L[2]),b0))
 left=[b0,R1,R2,ds,prod(lf,R2)]
 right=[R1,R2,R3,scale(prod(lf,ds),e/ka),scale(add(R4,scale(prod(lf,R3),2)),e/3)]
 W=[dual(ww)for ww in left];T=[dual(ww)for ww in right]
 # Equivalently invert one common five-by-five block, not 13 separate dense 73-tap systems.
 vecs=[inverse([w[8:]for w in W],[T[k][j]-sum(W[k][i]*N[i][j]for i in range(8))for k in range(5)])for j in range(13)]
 N[8:]=list(map(list,zip(*vecs)))
 # Matrix entries here act on local monomial coefficients. Exact block-triangularity implies literal strict
 # lower triangularity in *any* ordering of the distinct actual roots at each paired height.
 r=0
 for b in blocks:
  assert all(zero(N[i][j])for i in range(r,r+b.dim)for j in range(r,13));r+=b.dim
 return blocks,N,b0,ka
