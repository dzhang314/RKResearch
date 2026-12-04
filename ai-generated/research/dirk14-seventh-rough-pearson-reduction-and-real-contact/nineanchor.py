from ninegate import *
import ninefull as nf
import ninejoint as nj
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations,combinations
from functools import lru_cache
X=P([Z,O])
def detp(rows):
 return sum((sg*prod((rows[i][j]for i,j in enumerate(p)),start=P([O]))for p,sg in perms(len(rows))),P([]))
def syres(f,g,m,n):return M([[f[i-j]if 0<=i-j<=m else Z for i in range(m+n)]for j in range(n)]+[[g[i-j]if 0<=i-j<=n else Z for i in range(m+n)]for j in range(m)]).det()
def anchor():
 D0=replay();Y=D0['y'];A0=Y[0];U0=Y[1:];q=D0['q'];W=q['M5'];N=D0['m'];pb=D0['p'];t=D0['t'];r=D0['R'];v=D0['v'];P0=D0['h'];E=D0['e'];dp=D0['dp'];pr=X-r;rank=M([[dp(pr*Z0,E),dp(pr*Z0,N),dp(pr*Z0*X,N)]for Z0 in [(P0*X**j).derivative()for j in range(3)]]);print('regular rank-three determinant forcing zero diagonal squared',nz(rank.det()).str(12))
 EE=[P([]),-P([sum((pb[k]*N[k-j]for k in range(j+1,5)),Z)for j in range(4)])]
 for i in range(1,8):EE.append(X*EE[-1]+pb*N[i])
 for p in EE:checks(p.coeffs()[4:])
 EE=[P(p.coeffs()[:4])for p in EE];ZZ=[EE[j+1]-r*EE[j]for j in range(8)];dd=[N[j+1]-r*N[j]for j in range(7)];B=[]
 for j in range(5):B.append([ZZ[j+2]-v*ZZ[j+1],P([dd[j+2]-v*dd[j+1]]),P([-v**(j+3)/((j+2)*(j+3))]),ZZ[j+3]*(O/(j+3))-v*ZZ[j+2]*(O/(j+2))])
 pp=[detp(B[:3]+[B[j]])for j in(3,4)];checks(pp[0].coeffs()[5:]);checks(pp[1].coeffs()[6:])
 old=[P(p.coeffs()[:j])for p,j in zip(pp,[5,6])];div=[]
 for p in old:
  d,rem=mondiv(p,X-t);checks(rem.coeffs());div.append(d)
 valueRes=nz(syres(div[0],div[1],3,4));print('cofactor resultant (only seventh clock for these terminal data)',valueRes.str(10))
 # The original full20 reconstruction is unchanged. Substitute the certified scalar point and the three genuine real branch brackets; the first two digits are not used as proof data.
 fixed18=D0['c'];n=17;ax.WIDTH=n;M17=M([xx.d for xx in nj.model(D(A0),[D(z,[O if i==j else Z for j in range(n)])for i,z in enumerate(U0)])]);ax.WIDTH=1;slope=(-M17.solve(M([[ds(z)[0]]for z in nj.model(D(A0,[O]),list(map(D,U0)))]))).entries()
 im=M([[y.mid()for y in rr]for rr in M17.tolist()]).inv();rn=A('1e-96');CT=[xx.mid()for xx in U0];BT=[xx+A(0,rn)for xx in CT];ax.WIDTH=n
 def vj(aa):
  yy=nj.model(D(A0),[D(z,[O if j==i else Z for j in range(n)])for i,z in enumerate(aa)]);return M([[h.v]for h in yy]),M([h.d for h in yy])
 fc,_=vj(CT);_,jb=vj(BT);K=M([[int(i==j)for i in range(n)]for j in range(n)])-im*jb;lips=max(sum(abs(x).upper()for x in row)for row in K.tolist());off=max(abs(x).upper()for x in (im*fc).entries());assert off+lips*rn<rn;fixed17=[off,lips,jb.det()]
 op=nj.proof;old_a=nj.a0;oi=nf.isolated;replacement={'.34585822':'.34714668888','.82762166':'.82138315069','11.87514592':'-17.84174476956','.24369015':'.24273739583','.79427695':'.7938664704'}
 try:
  nj.proof=lambda:(U0,fixed17,slope);nj.a0=A0;nf.isolated=lambda p,z:oi(p,replacement[str(z)]);ret=nf.tableau()
 finally:nj.proof=op;nj.a0=old_a;nf.isolated=oi
 c,b,f,g,h,aa,QQ=ret;phys=1-QQ['d']*t;comp=QQ['C3']*QQ['kap'];nz(comp(phys));dlo=min(abs(phys-z).lower()for z in QQ['fresh']);assert dlo>A('.12');print('new physical site is not a compensating root: monic cubic value',comp(phys).str(10),'distance to either free site exceeds .12')
 for z in c:nz(phys-z)
 return ret
if __name__=='__main__':anchor()

