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

K,A,cs=old_replay(29,4,23)
x=A.x
R=A.R
pair=x*x-3*x+10
assert A.U%pair==0 and pgcd(pair,A.D11*(x-2)*A.old11).degree()==0
V=A.rem(A.H11*A.inv2(A.D11,pair),pair)
W=A.rem(A.P-A.m*V,pair)
def ft(y,v,w):return [v*y**j for j in range(6)]+[(A.P if y is x else A.P(y))*y**j for j in range(4)]+[(y-1/A.t)*A.phi(y)]
N=A.old_data_scalar(ft,physical=True)
for D,v,w in [(A.T,A.VT,A.WT),(pair,V,W)]:
 if D==pair:N.append(ft(A.x10,A.v10,A.w10))
 N.extend(list(map(list,zip(*[A.coe2(A.rem(q,D))for q in ft(x,v,w)]))))
assert len(N)==10
for j in range(11):
 ids=[i for i in range(11)if i!=j]
 a8b=solve([[row[i]for i in ids]for row in N],[-row[j]for row in N],K.one)
 if a8b is not None:break
else:raise AssertionError('grade-8 rank')
a8b.insert(j,K.one)
a8=R.from_dict({(j,):q for j,q in enumerate(a8b[:6])})
c8=A.P*R.from_dict({(j,):q for j,q in enumerate(a8b[6:10])})+a8b[10]*(x-1/A.t)*A.phi(x)
fp=A.old11*(x-2)*pair
ell=A.quo(a8*A.H11+c8*A.D11,fp)

assert a8.degree()==5 and c8.degree()==8 and ell==16*x+28
assert pgcd(fp,fp.diff(x)).degree()==0 and fp.degree()==9
rho=-ell.get((0,),K.zero)/ell[1,]
assert rho==K(20) and a8(rho)==K(27) and c8(rho)==K(21)
aa,cc=A.quo(a8,x-2),A.quo(c8,x-2)
assert aa.degree()==4 and cc.degree()==7 and pgcd(aa,cc)==R.one
D=A.square(-c8,a8)
assert D.degree()==16
T=A.quo(D,(x-2)*fp)
assert T.degree()==6 and pgcd(T,T.diff(x)).degree()==0
assert T.monic()==x**6+21*x**5+24*x**4+26*x**3+21*x*x+3*x+27
mid=K(1)/2
assert A.d5(mid)==K.zero and A.phi(mid/A.t)==-K(5)/K(1344)
print('original ten-site grade-eight fit: nine distinct prefix clocks; exact affine quotient 16*X+28')
print('the sole residue candidate 20 has head/constant residues 27,21; degree 4/7 old-deflated gcd is one')
print('degree-16 norm divides the entire old prefix; the degree-six tail specialization is squarefree')
print('late-repeat filter uses no stage-thirteen reconstruction; same regular scope and no unrestricted change')
