from hashlib import sha256
from pathlib import Path
from flint import fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
pp=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection'/'replay.py'
assert sha256((pp.parent/'SHA256SUMS').read_bytes()).hexdigest()=='42204309c8cc440c22e11d2ef96870bf5d87c4316f12f905987295569dba07c0'
assert sha256(pp.read_bytes()).hexdigest()=='637663569187e16710d8a782bccb34d9bcc57071f17375bee30ff7cb668148c7'
raw=pp.read_text().split('\nK,A,cs=old_replay(23,22,6)',1)[0]
exec(compile(raw,str(pp),'exec'))
head=src.read_text().split('\nfrom pathlib import Path',1)[0]
oldline='    vals=s.solve_rows(Rrows[:3],x10)'
assert head.count(oldline)==1
alt='    vals=next((z for i in range(4) if (z:=s.solve_rows([row for j,row in enumerate(Rrows) if i!=j],x10)) is not None),None)'
exec(compile(head.replace(oldline,alt),str(src),'exec'))

C=g['C'];t,r=C.gens()
r0=g['r']
Dg,Cp,Hp=(g[n]for n in ('Dg','Cp','Hp'))
sq=Hp*Hp-Hp*Cp*g['rr']-g['qq']*Cp*(g['P']*Cp-g['m']*Hp)
B=g['B10'](r0).n
assert Dg(r0).n.degrees()==(18,8) and B.degrees()==(17,5)
assert all(e==1 for h,e in B.factor()[1])
bb={h.degrees():h for h,e in B.factor()[1]}
assert set(bb)=={(0,1),(4,1),(13,3)}
assert bb[(0,1)] in (r-2,2-r) and bb[(4,1)].gcd(g['pi'].n).degrees()==(4,1)
A0=bb[(13,3)]
A1=g['Fcurve']
A2=sq(r0).n
assert A2.degrees()==(64,28)
R1=A0.resultant(A2,1)
R2=A0.resultant(A1,1)
assert R1.degrees()==(451,0) and R2.degrees()==(688,0)
G=R1.gcd(R2)
assert G.degrees()==(335,0)
fc={(p.degrees()[0],e):p for p,e in G.factor()[1]}
assert set(fc)=={(187,1),(4,5),(1,8),(4,30)}
Q4=528*t**4-528*t**3+180*t*t-24*t+1
L4=1584*t**4-1320*t**3+360*t*t-36*t+1
assert fc[(4,30)] in (Q4,-Q4) and fc[(4,5)] in (L4,-L4) and fc[(1,8)] in (t,-t)
Q0=g['RF'](Q4)
assert g['H'](g['RF'](2))==-80*g['t']*Q0
for f in (A0,A1,A2):
 c=C.from_dict({(i,0):k for (i,j),k in f.to_dict().items()if j==0})
 assert c%L4==0

def place(prime,tv,tf,rr,td):
 Z=fmpz_mod_poly_ctx(prime)
 p=Z([int(tf.to_dict().get((j,0),0))for j in range(td+1)])
 assert p.degree()==td and p(tv)==0 and p.derivative()(tv)!=0
 def sp(q):
    tab=q.to_dict()
    return Z([sum(int(tab.get((i,j),0))*pow(tv,i,prime)for i in range(q.degrees()[0]+1))for j in range(q.degrees()[1]+1)])
 F=[sp(q)for q in (A0,A1,A2)]
 assert F[0].degree()==3
 assert F[0].gcd(F[1]).gcd(F[2])==Z.gen()-rr
place(17,15,L4,0,4)
place(13,9,fc[(187,1)],8,187)
print('exact zero-tenth-pivot projections: t degrees 451 and 688, common t degree 335; surviving field degrees 4 and 187')
print('quartic has a characteristic-zero common root r=0 and at the simple 17 place only a linear common gcd, so the true r=0 is impossible')

K=GF(13);A=Chart(K,K(9),K(8),K(8))
r0=K(8);x=A.x
assert A.x10==r0 and A.U.degree()==4
assert pgcd(A.old11*(x-2),(A.old11*(x-2)).diff(x)).degree()==0
cc=pair_coeff(A)
assert len(cc)==2 and [int(polarized(*q,A.U,K))for q in cc]==[10,10]
print('irreducible degree187 field: simple 13 place t=9,r residue 8; an original alternate tenth minor is a unit and both unordered compounds are 10')
print('complete Dg(X10)=0 exclusion in the original regular F chart, independent of the grade-eight affine branch')
