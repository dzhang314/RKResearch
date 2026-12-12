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

def grade13_filter(A,pair):
 K,x,R=A.K,A.x,A.R
 k,l=K.zero,K.one
 I,H=A.D11,A.H11
 assert A.U%pair==R.zero and pgcd(pair,I).degree()==0
 assert pgcd(pair,(x-2)*A.old11).degree()==0 and pgcd(pair,pair.diff(x)).degree()==0
 Dinv=A.inv2(I,pair)
 def rp(f):return A.rem(f,pair)
 def c2(f):return A.coe2(rp(f))
 V,W=rp(H*Dinv),rp(A.P-A.m*H*Dinv)
 mat=[row[:-1]for row in A.rows11]; neg=[-row[-1]for row in A.rows11]
 taus=[rp((x-2)*det(cols(mat,neg,j),R.one)*Dinv)for j in range(1,4)]
 for row in A.rows11:
    assert rp(row[0]*V+dot(row[1:4],taus)*A.inv2(x-2,pair)+row[4])==R.zero
 assert rp(A.square(V,R.one))==R.zero

 def evaluations(fun):
    dat=A.old_data_scalar(fun,physical=True)
    raw=fun(x,A.VT,A.WT)
    dat.extend(list(map(list,zip(*[A.coe2(A.rem(z,A.T))for z in raw]))))
    dat.append(fun(A.x10,A.v10,A.w10))
    dat.extend(list(map(list,zip(*[c2(z)for z in fun(x,V,W)]))))
    assert len(dat)==10
    return dat
 M=evaluations(lambda x,v,w:[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[A.phi(x)])
 for skip in range(10):
    ids=[i for i in range(10)if i!=skip]
    full=[M[i]for i in ids]
    if solve(full,[k]*9,l) is not None:break
 else:raise AssertionError('grade-seven calibration rank')
 ab=A.init_rows([(A.x10,A.v10,A.w10)])
 rows=[]
 VT,WT=A.VT,A.WT
 for i,row in enumerate(ab):
    if i<3:
       rr=A.EE[i]+A.FF[i]*V+(W-A.W(x,V) if i==2 else R.zero)
    else:rr=12*A.db(x,V)
    rows.append(row[:-1]+[R(j)for j in c2(rr)]+[row[-1]])

 for i,Tk in enumerate((lambda y,v,w:y**6,lambda y,v,w:y**3*v,lambda y,v,w:y*w)):
    ff=A.fit0(Tk)
    ig=lambda y,v:dot(ff,A.gg(y,v))
    st=lambda y:y**7/7 if i==0 else y*0
    dt=lambda y,v,w:Tk(y,v,w)-dot(ff,A.bb(y,v))
    row=lambda y,v,w:ig(y,v)-st(y)
    dyt=A.coe2(A.rem(dt(x,VT,WT),A.T))
    dz=dt(A.x10,A.v10,A.w10)
    rhs=A.old_data_scalar(row,physical=True)+A.coe2(A.rem(row(x,VT,WT),A.T))
    rhs.append(row(A.x10,A.v10,A.w10)+dot(dyt,A.tau10))
    rhs.extend(c2(row(x,V,W)+dot(dyt+[dz],taus)))
    cs=solve(full,[rhs[j]for j in ids],l)
    assert cs is not None and dot(M[skip],cs)==rhs[skip]
    aa=R.from_dict({(j,):vj for j,vj in enumerate(cs[:5])})
    bb=R.from_dict({(j,):vj for j,vj in enumerate(cs[5:8])})
    head=ig(x,l)-ig(x,k)-aa+A.m*bb
    const=ig(x,k)-st(x)-A.P*bb-cs[8]*A.phi(x)
    rows.append([head,*map(R,dyt+[dz]+c2(dt(x,V,W))),const])
 assert len(rows)==7
 for D in combinations(range(7),5):
    M0=[[rows[i][j].get((0,),k)for i in D]for j in (1,2,3,4,5)]
    if solve(M0,[k]*5,l) is not None:break
 else:raise AssertionError('five donor rank')
 Q=[]
 for i,row in enumerate(rows):
    if i in D:continue
    ss=solve(M0,[r.get((0,),k)for r in row[1:6]],l)
    assert ss is not None
    Q.append((row[0]-dot(ss,[rows[j][0]for j in D]),row[-1]-dot(ss,[rows[j][-1]for j in D])))
 O=A.old11*pair
 OO=O*(x-2)**2
 F0=Q[0][0]*Q[1][1]-Q[1][0]*Q[0][1]
 f0=A.quo(F0,OO)
 assert f0.degree()<=1
 assert all(Qi[0].degree()<=4 and Qi[1].degree()<=7 for Qi in Q)
 out=[]
 for a,c in Q:
    out.append(A.quo(A.square(-c,a),OO))
 assert max(y.degree()for y in out)<=4
 feat8=lambda y,v,w:[v*y**j for j in range(6)]+[(A.P if y is x else A.P(y))*y**j for j in range(4)]+[(y-1/A.t)*A.phi(y)]
 M8=evaluations(feat8)
 for j in range(11):
    ids8=[i for i in range(11)if i!=j]
    f8=solve([[row[i]for i in ids8]for row in M8],[-row[j]for row in M8],l)
    if f8 is not None:break
 else:raise AssertionError('grade-eight band rank')
 f8.insert(j,l)
 h8=R.from_dict({(i,):f8[i]for i in range(6)})
 c8=A.P*R.from_dict({(i,):f8[i+6]for i in range(4)})+f8[10]*(x-1/A.t)*A.phi(x)
 mixed=[A.quo(a*c8-c*h8,OO)for a,c in Q]
 assert max(y.degree()for y in mixed)<=2
 gg=f0
 for z in out+mixed:gg=pgcd(gg,z)
 repeat=O
 for h in [a for a,c in Q]+[h8]:repeat=pgcd(repeat,h)
 return f0,out,mixed,gg,repeat


p,t0=29,4
M=fmpz_mod_poly_ctx(p)
F=g['Fcurve'].to_dict()
Fr=M([sum(int(F.get((i,j),0))*pow(t0,i,p)for i in range(127))for j in range(37)])
assert Fr.degree()==36 and Fr.gcd(Fr.derivative()).degree()==1
ff=Fr.factor()[1]
assert sorted((h.degree(),m)for h,m in ff)==[(1,2),(10,1),(24,1)]
for h,m in ff:
 K=Ext(Poly.from_dict({(i,):int(z)for i,z in enumerate(h.coeffs())},(symbols('r0'),),domain=GF(p)))
 r=K.generator;t=K(t0)
 def rv(poly):return sum((K(int(z))*t**int(i)*r**int(j)for (i,j),z in poly.to_dict().items()),K.zero)
 v0,v1=g['sqrs'][0][0],g['sqrs'][0][1]
 a,b,c,d=rv(v0.n),rv(v0.d),rv(v1.n),rv(v1.d)
 assert b!=K.zero and c!=K.zero and d!=K.zero
 xt=-a*d/(b*c)
 A=Chart(K,t,r,xt)
 cs=pair_coeff(A)
 if h.degree()!=1:
    assert any(polarized(*c,A.U,K)!=K.zero for c in cs)
    continue
 assert r==K(23) and xt==K(22)
 assert pgcd(A.U,A.U.diff(A.x)).degree()==0
 x=A.x
 u,v,w=cs[0]
 assert w!=K.zero
 prod=-(u+v*x)/w
 a,b,c,d=[A.U.get((i,),K.zero)for i in (3,2,1,0)]
 d1=x**3-2*x*prod+a*(x*x-prod)+b*x+c
 d0=prod*prod-x*x*prod-a*x*prod-b*prod+d
 assert pgcd(d1,d0)==x-3 and prod(K(3))==K(10)
 pair=x*x-3*x+10
 assert all(u+3*v+10*w==K.zero for u,v,w in cs)
 assert A.U%pair==0 and pgcd(pair,pair.diff(x)).degree()==0
 assert pgcd(profile_polynomials(A)[0],pair).degree()==0
 labels=A.old11*(x-2)*pair
 assert pgcd(labels,labels.diff(x)).degree()==0
 f0,ss,mm,gg,rep=grade13_filter(A,pair)
 assert f0==0 and gg==A.R.one and rep==A.R.one
 assert all(q.degree()==4 for q in ss)
 assert pgcd(ss[0],ss[1])==x**4+8*x**3+12*x*x+28*x+9
 assert mm==[6*x*x+27*x+12,13*x*x+15*x+26]
print('degree-36 t=4 mod29 fibre: doubled r=23 plus simple degrees 10 and 24; both higher-degree components fail the unordered pair projection')
print('r=23 has exactly one possible unordered pair (sum,product)=(3,10), with distinct geometric roots and all old/head/calibration guards checked')
print('actual thirteenth unit quartics, mixed grade-eight quadratic gate and old-fibre head guard exclude this remaining component')
print('conditional regular t=4 mod29 exclusion; no other congruence or unrestricted stage conclusion')
