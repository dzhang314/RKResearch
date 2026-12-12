from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2'
assert sha256(src.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
chunks=src.read_text().split('\nfrom pathlib import Path')
assert len(chunks)==2
exec(compile(chunks[0],str(src),'exec'))
def cols(I,a,j):
 return [[a[i] if k==j else b for k,b in enumerate(r)]for i,r in enumerate(I)]
def profile_polynomials(A):
 K=A.K;x=A.x;R=A.R
 Z=A.old11*(x-2)
 coeff=[row[:-1]for row in A.rows11]
 I=det(coeff,R.one)
 ns=[det(cols(coeff,[-r[-1]for r in A.rows11],j),R.one)for j in range(4)]
 H=ns[0]
 V=H
 W=A.P*I-A.m*H
 # Fit through the eight physical rows 3..10.
 feat=lambda x,v,w:[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[A.phi(x)]
 N=A.old_data_scalar(feat,physical=True)
 N.extend(list(map(list,zip(*[A.coe2(A.rem(z,A.T))for z in feat(x,A.VT,A.WT)]))))
 N.append(feat(A.x10,A.v10,A.w10))
 for j in range(9):
    M=[[v for k,v in enumerate(row)if k!=j]for row in N]
    ds=solve(M,[-row[j]for row in N],K.one)
    if ds is not None:break
 else:raise AssertionError('first-eight rank')
 def lift(v,g):
    return v[:j]+[g]+v[j:]
 d=lift(ds,K.one)
 fh=[V*x**n for n in range(5)]+[W*x**n for n in range(3)]+[A.phi(x)*I]
 hv=[x**n for n in range(5)]+[-A.m*x**n for n in range(3)]+[R.zero]
 p0=A.quo(dot(d,fh),Z)

 ps=[p0]
 for Tk in (lambda x,v,w:x**3*v,lambda x,v,w:x*w):
    f0=A.fit0(Tk)
    gi=lambda x,v:dot(f0,A.gg(x,v))
    gV=gi(x,K.one)-gi(x,K.zero)
    gd=lambda x,v,w:Tk(x,v,w)-dot(f0,A.bb(x,v))
    dz=A.coe2(A.rem(gd(x,A.VT,A.WT),A.T))
    d10=gd(A.x10,A.v10,A.w10);dg=dz+[d10]
    frow=lambda x,v,w:gi(x,v)
    rhs=A.old_data_scalar(frow,physical=True)
    rhs.extend(A.coe2(A.rem(gi(x,A.VT),A.T)))
    rhs.append(gi(A.x10,A.v10)+dot(dz,A.tau10))
    cs=solve(M,rhs,K.one)
    assert cs is not None
    ci=lift(cs,K.zero)
    outnum=gi(x,K.zero)*I+gV*H+(x-2)*dot(dg,ns[1:])-dot(ci,fh)
    ps.append(A.quo(outnum,Z))
 assert all(q.degree()<=2 for q in ps)
 return ps

def polarized(u,v,w,U,K):
 assert U.degree()==4 and U[4,]==K.one
 from itertools import combinations
 C = [[K.zero]*4 for _ in range(4)]
 for i in range(3):C[i+1][i]=K.one
 for i in range(4):C[i][3]=-U.get((i,),K.zero)
 pairs=list(combinations(range(4),2))
 D=[]
 def kr(i,j):return K.one if i==j else K.zero
 for a,b in pairs:
    row=[]
    for i,j in pairs:
        # Additive compound C^[2] and multiplicative compound Lambda^2 C.
        add=C[a][i]*kr(b,j)+kr(a,i)*C[b][j]-C[b][i]*kr(a,j)-kr(b,i)*C[a][j]
        mul=C[a][i]*C[b][j]-C[b][i]*C[a][j]
        row.append(u*kr(a,i)*kr(b,j)+v*add+w*mul)
    D.append(row)
 return det(D,K.one)

def pair_coeff(A):
 ps=profile_polynomials(A)
 p0,p1,p2=([q.get((i,),A.K.zero)for i in range(3)]for q in ps)
 cc=[]
 for pp in (p1,p2):
    u,v,w=(pp[1]*p0[0]-pp[0]*p0[1],pp[2]*p0[0]-pp[0]*p0[2],pp[2]*p0[1]-pp[1]*p0[2])
    if any(q!=A.K.zero for q in (u,v,w)):cc.append((u,v,w))
 assert cc
 assert det([p0,p1,p2],A.K.one)==A.K.zero
 return cc


oncurve=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((oncurve.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(oncurve.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
g={'__file__':str(oncurve)}
chunks=oncurve.read_text().split('guard.update(D_at_late=',1)
assert len(chunks)==2
with redirect_stdout(StringIO()):
 exec(compile(chunks[0],str(oncurve),'exec'),g)

def old_replay(p,t,r):
 K=GF(p)
 def val(poly):
    return sum(int(z)*pow(t,int(i),p)*pow(r,int(j),p)for (i,j),z in poly.to_dict().items())%p
 assert val(g['Fcurve'])==0
 a,b=(g['sqrs'][0][i]for i in range(2))
 x10=-val(a.n)*val(b.d)*pow(val(a.d)*val(b.n)%p,-1,p)%p
 A=Chart(K,K(t),K(r),K(x10))
 cs=pair_coeff(A)
 assert len(cs)==2
 return K,A,cs

K,A,cs=old_replay(23,22,6)
assert [int(polarized(*c,A.U,K))for c in cs]==[9,3]
assert A.x10==K(20) and A.U==A.R.from_dict({(i,):K(a)for i,a in enumerate([12,8,7,12,1])})
# Check the indexing of the additive and multiplicative compounds with
# a repeated root. This is not used to infer distinct physical clocks.
vals=[K(1),K(1),K(2),K(3)]
U=A.R.one
for a in vals:U*=A.x-a
u,v,w=(K(i)for i in (4,5,6))
pval=K.one
for i in range(4):
 for j in range(i):
    pval*=u+v*(vals[i]+vals[j])+w*vals[i]*vals[j]
assert polarized(u,v,w,U,K)==pval
print('regular F pair compound witness (23,22,6): rank-two quadratic span, scalar residues 9 and 3; repeated-root indexing checked')
K,A,cs=old_replay(29,4,23)
S,P=K(3),K(10)
q=A.x*A.x-S*A.x+P
assert A.U%q==0 and S*S-4*P!=K.zero
assert all(u+v*S+w*P==K.zero and polarized(u,v,w,A.U,K)==K.zero for u,v,w in cs)
print('the (29,4,23) residue still has distinct unordered pair (sum,product)=(3,10); no characteristic-zero lift inferred')
print('exact regular unordered-root pair projection without an eleventh or twelfth field extension')
