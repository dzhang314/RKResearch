from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from flint import fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
sym=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
for path,man,sha in (
    (sym,'119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2',
         '6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'),
    (old,'7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9',
         '60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3')):
 assert sha256((path.parent/'SHA256SUMS').read_bytes()).hexdigest()==man
 assert sha256(path.read_bytes()).hexdigest()==sha
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(old.read_text().split('guard.update(D_at_late=',1)[0],str(old),'exec'),g)
src=sym.read_text().split('\nfrom pathlib import Path',1)[0]
sp=src.split('\n    Rrows=s.init_rows([])',1)
assert len(sp)==2
head=sp[0]+'\n    return\n'+sp[1][sp[1].index('\n def quo('):]
ns={}
exec(compile(head,str(sym),'exec'),ns)
p,t,r=47,9,23
P=fmpz_mod_poly_ctx(p);X=P.gen()
def ev(poly):
 return sum(int(c)*pow(t,i,p)*pow(r,j,p)for (i,j),c in poly.to_dict().items())%p
def qval(q):
 assert ev(q.d)!=0
 return ev(q.n)*pow(ev(q.d),-1,p)%p
assert ev(g['Fcurve'])==0
lead=sum(int(c)*pow(t,i,p) for (i,j),c in g['Fcurve'].to_dict().items()if j==36)%p
assert lead!=0
B10=P([qval(q)for q in g['B10'].a])
assert B10==16*(X-23)*(X-9)
K=ns['GF'](p)
B=ns['Chart'](K,K(t),K(r))
R=B.init_rows([])
x=B.x
cut=(x-1)*(x-2)**2*B.Q*B.T
Q=B.quo(ns['det'](R,B.R.one),cut)
assert Q.degree()==2 and Q.monic()==B.R.from_dict({(i,):K(int(a))for i,a in enumerate(B10.monic().coeffs())})
print('F leader and original B10 factorization:',lead,B10.factor())
data={}
for a in (23,9):
 x0=K(a)
 for I in combinations(range(4),3):
    rs=[R[i]for i in I]
    d=ns['det']([[v(x0)for v in row[:-1]]for row in rs],K.one)
    if d==0:continue
    vals=B.solve_rows(rs,x0)
    assert vals is not None and B.row_check(R,vals,x0)
    v=vals[0]
    q=B.square(B.R(v),B.R.one)(x0)
    data[a]=I,d,vals,q
    break
 assert a in data
 print('genuine tenth',a,'original subsystem',I,'determinant',int(d),'head/taps',
       [int(v)for v in vals],'square residual',int(q))
assert data[23][-1]!=0 and data[9][-1]==0

src=src.replace('    self.U=U.monic()', '    self.Uleader=U[4,]\n    self.U=U.monic()')
src=src.replace('    return b12.monic(),out',
                '    self.B12leader=b12[2,]\n    return b12.monic(),out')
# Use the exact same nonzero subsystem witnessed for the remaining root.
src=src.replace('vals=s.solve_rows(Rrows[:3],x10)',
                'vals=s.solve_rows([Rrows[i]for i in SUB],x10)')
a={'SUB':data[9][0]}
exec(compile(src,str(sym),'exec'),a)
C=a['Chart'](K,K(t),K(r),K(9))
assert C.v10==data[9][2][0] and C.tau10==data[9][2][1:]
uq=P([int(C.U.get((i,),K.zero))for i in range(5)])
assert uq==X**4+28*X**3+25*X**2+7*X+40 and C.Uleader!=0
U=a['Poly'].from_dict(C.U.to_dict(),(a['symbols']('Y'),),domain=K)
L=a['Ext'](U);D=a['Chart'](L,L(t),L(r),L(9));y=L.generator
norm=lambda y0:int(a['norm_ext'](y0))
ld=norm(D.D11(y))
assert ld!=0
solve0=a['solve'];cal=[]
def check_solve(M,rhs,one):
 ans=solve0(M,rhs,one)
 if ans is not None:
    det=a['det'](M,one)
    n=norm(det)
    assert n!=0
    cal.append((len(M),n))
 return ans
a['solve']=check_solve
J,S=D.stage12(y)
lead12=norm(D.B12leader)
assert lead12!=0 and sum(i==9 for i,n in cal)==3
out=[]
for rpoly in S:
 u,v=D.coe2(rpoly % J)
 value=u*u-u*v*J.get((1,),L.zero)+v*v*J[0,]
 out.append(norm(value))
assert out==[9,3,17]
print('tenth 9: original eleventh quartic and leader',uq,int(C.Uleader))
print('eleventh head norm, selected row solve norms, twelfth leader norm',ld,cal,lead12)
print('original twelfth cleared-square norms',out)
