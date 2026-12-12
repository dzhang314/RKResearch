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

from sympy.polys.domains import QQ
def fixed(R,x,K):
 D=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 phi=132*x**7/7-55*x**6+60*x**5-30*x**4+20*x**3/3-x*x/2
 T=(x-1)*phi
 J=221760*x**4-443520*x**3+298872*x*x-77112*x+K(29778)/5
 assert (T*J)%D==R.one
 return D,J
R,u=ring('u',QQ)
D,J=fixed(R,u,QQ)
assert D(QQ(1)/2)==0 and (D.diff(u))(QQ(1)/2)!=0

from itertools import combinations
def check_prefix(p,t,r,expect):
 K=GF(p)
 def ev(poly):return sum(int(z)*pow(t,int(i),p)*pow(r,int(j),p)for (i,j),z in poly.to_dict().items())%p
 assert ev(g['Fcurve'])==0
 a,b=(g['sqrs'][0][j]for j in (0,1))
 assert ev(a.d)!=0 and ev(b.d)!=0 and ev(b.n)!=0
 xt=K(-ev(a.n)*ev(b.d))/K(ev(a.d)*ev(b.n))
 A=Chart(K,K(t),K(r),xt)
 x,R=A.x,A.R
 D,J=fixed(R,x,K)
 H=R.from_dict({(i,):a/A.t**i for (i,),a in A.H11.items()})
 assert pgcd(H,D).degree()==0
 v=(H*(x-2*A.t)*J)%D
 cols=[v,(x*v)%D,(x*x*v)%D]
 T=[[a.get((i,),K.zero)for a in cols]for i in (1,2,3,4)]
 ms=[int(det([T[j]for j in I],K.one))for I in combinations(range(4),3)]
 assert ms==expect
 return ms
for p,t,r,ee in [(23,22,6,[2,7,4,20]),(29,4,23,[26,27,19,16]),(47,35,16,[5,30,29,39])]:
 assert check_prefix(p,t,r,ee)==ee
print('fixed quintic inverse checked exactly over Q and in the three residue fields')
print('first-eight zero-affine projected minors: (23,22,6): 2 7 4 20; (29,4,23): 26 27 19 16; (47,35,16): 5 30 29 39')
print('projection consumes no eleventh, twelfth or later clock and does not exclude the full regular F intersection')
