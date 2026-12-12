from hashlib import sha256
from pathlib import Path
from itertools import combinations
from flint import fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
past=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection'/'replay.py'
assert sha256((past.parent/'SHA256SUMS').read_bytes()).hexdigest()=='42204309c8cc440c22e11d2ef96870bf5d87c4316f12f905987295569dba07c0'
assert sha256(past.read_bytes()).hexdigest()=='637663569187e16710d8a782bccb34d9bcc57071f17375bee30ff7cb668148c7'
blocks=past.read_text().split('\nK,A,cs=old_replay(23,22,6)',1)
assert len(blocks)==2
exec(compile(blocks[0],str(past),'exec'))

def inverse(a,b):
 R=b.ring
 c,d=a%b,b
 v,w=R.one,R.zero
 while d!=0:
    q,n=divmod(c,d)
    c,d=d,n;v,w=w,v-q*w
 assert c.degree()==0
 return (v/c[0,])%b

def independent(cols,K,nn=5):
 from itertools import combinations
 d=len(cols)
 for sz in range(d,-1,-1):
    for I in combinations(range(d),sz):
        for J in combinations(range(nn),sz):
            if det([[cols[i][j]for i in I]for j in J],K.one)!=K.zero:
                return list(I)
 raise AssertionError('rank')

def minors_of_clock(P,theta,W,K):
 x=P.ring.gens[0];z=K.zero
 Z=P.ring(theta)%P
 W=[P.ring(q)%P for q in W]
 rr,y=ring('rho',K)
 coef=lambda p:[p.get((j,),z)for j in range(5)]
 ids=independent([coef(w)for w in W],K)
 sel=[W[j]for j in ids]
 cur=[coef(x*w%P)for w in sel]
 bef=[coef(w)for w in sel]
 vv=coef(Z)
 M=[[rr(c[j])-y*b[j]for b,c in zip(bef,cur)]+[rr(vv[j])]for j in range(5)]
 ds=[det([M[j]for j in I],rr.one)for I in combinations(range(5),len(ids)+1)]
 assert any(m!=0 for m in ds)
 assert max(q.degree()for q in ds)<=len(ids)
 gg=rr.zero
 for q in ds:gg=pgcd(gg,q)
 return y,ids,M,gg

def test_orig(p,t,r):
 K,A,cc=old_replay(p,t,r);x,R=A.x,A.R
 H,I=A.H11,A.D11
 assert H.degree()==5 and I.degree()==2 and pgcd(H,I).degree()==0
 inv=inverse(H,I)
 u,v,w=cc[0]
 if w!=K.zero:
    pairA,pairB=x*x-u/w,-x-v/w
 else:
    assert v!=K.zero
    pairA,pairB=x*x+u*x/v,R.one
 def dc(q):
    T=A.old11*q # Six old singletons plus two proposed clocks.
    A1=(T*inv)%I
    B6=A.quo(T-H*A1,I)
    assert T.degree()<=8 and B6.degree()<=6
    assert H*A1+I*B6==T
    return B6
 B0,B1=dc(pairA),dc(pairB)
 assert pgcd(A.P,(x-2)*(x-1/A.t)*A.phi(x)).degree()==0
 Z=((x-1/A.t)*A.phi(x))*inverse(x-2,A.P)%A.P
 y,ids,M,gg=minors_of_clock(A.P,Z,[B0,B1,-H,-x*H],K)
 return K,A,pairA,pairB,y,ids,M,gg
for p,t,r,coeff in [(23,22,6,[19,15,4,9,1]),(29,4,23,[6,25,19,17,1]),(47,35,16,[44,0,16,41,1])]:
 K,A,pairA,pairB,y,ids,M,gg=test_orig(p,t,r)
 assert len(ids)==4 and gg==sum(K(a)*y**i for i,a in enumerate(coeff))
 if p==29:
    x=A.x
    q=x*x-3*x+10
    assert pairA+3*pairB==q and A.U%q==0
    invH=inverse(A.H11,A.D11)
    pa=A.old11*q
    c=A.quo(pa-A.H11*((pa*invH)%A.D11),A.D11)
    Z=((x-1/A.t)*A.phi(x))*inverse(x-2,A.P)%A.P
    y,rr,_,dd=minors_of_clock(A.P,Z,[c,-A.H11,-x*A.H11],K)
    assert len(rr)==3 and dd==1
from sympy.polys.domains import QQ
R,x=ring('x',QQ)
for W,d in (([R.one,x],2),([x,x*x,x**4],3),([R.one,x,R.one+x,R.one],2)):
 y,ids,M,gg=minors_of_clock(x**5-x-1,R.one,W,QQ)
 assert len(ids)==d and gg==1
print('rank-four old-prefix match quartics verified at residues 23/22/6, 29/4/23 and 47/35/16')
print('fixing the remaining p29 unordered pair yields rank three and constant match gcd, without a first-ten grade-eight fit')
print('rank-two and rank-three compressed cyclic projection checks passed; no reverse-ratio or unrestricted claim')
