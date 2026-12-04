"""Expanded resultant and its independently verified structural factor at equal openings."""
from pathlib import Path
import runpy,os,ast,json,itertools,hashlib
from flint import fmpz_mpoly_ctx
R=Path(os.environ['RK_NATIVE_DIR'])
H=runpy.run_path(os.environ['RK_REFLECTION_EXACT'])
g,u,D,m,Z=(H[i]for i in ('g','u','D','guard','Z'))
r=[H['eq'](a)for a in H['r']];masses=[H['eq'](a)for a in H['s']];k=[H['eq'](a)for a in H['k']]
def qres(a,b,c,A,B,C):return (a*C-c*A)**2-(c*B-b*C)*(b*A-a*B)
def eigrows(r,m,k):
    C=list(zip(r,m,k))
    d0=det3(C[1],C[2],C[0])
    return [d0,-det3(C[3],C[2],C[0]),det3(C[3],C[1],C[0]),-det3(C[3],C[1],C[2])]
def det3(x,y,z):return x[0]*(y[1]*z[2]-y[2]*z[1])-y[0]*(x[1]*z[2]-x[2]*z[1])+z[0]*(x[1]*y[2]-x[2]*y[1])
def det4(M):
    return sum((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*M[0][p[0]]*M[1][p[1]]*M[2][p[2]]*M[3][p[3]]for p in itertools.permutations(range(4)))
U=fmpz_mpoly_ctx.get(('a','b','c','A','P','Q','C'));a,b,c,A,P,Q,C=U.gens()
d=P-Q;z=qres(a,2*b,c,A,P+Q,C)
mu=eigrows([a,b,b,c],[2*A,P+Q,P+Q,2*C],[A,P,Q,C])
assert mu==[d*(2*b*A-a*(P+Q)),d*(a*C-c*A),d*(a*C-c*A),d*(c*(P+Q)-2*b*C)]
assert mu[0]*mu[3]-mu[1]*mu[2]==-d*d*z
h=2*b;Hh=P+Q
assert det4([[a,h,c,0],[0,a,h,c],[A,Hh,C,0],[0,A,Hh,C]])==z
print('free seven-variable identity: all four Segre minors carry the alternating coefficient once; gate = -Delta^2 times the fixed (2,2) Sylvester determinant')
assert r[1]==r[2] and masses==[k[0]*2,k[1]+k[2],k[1]+k[2],k[3]*2]
actual=qres(r[0],2*r[1],r[3],k[0],k[1]+k[2],k[3])
d0,d1,d2,d3=eigrows(r,masses,k);assert d1==d2
assert d0*d3-d1*d2==-(k[1]-k[2])**2*actual
S=Z.constant(0)
for j in range(19):
    t=(R/f'SDIRK8ValuationClockP{j:02d}.lean').read_text()
    layers=ast.literal_eval(t.split(':=',1)[1].split('\n\nend ',1)[0].strip())
    for i,row in enumerate(layers):
        S+=sum(c*g**k0 for k0,c in enumerate(row))*(2*u)**i*u**(2*j)
E=S//D**2;assert S==D**2*E and E.gcd(D).is_one()
assert actual==-802816*m**4*E and 112**2*802816==10070523904
def stats(p):return tuple(p.degrees())[:2],len(p),p.content(),max(abs(int(x)).bit_length()for x in p.coeffs())
print('bidegree, nonzero terms, content, height bits: S',stats(S),'D',stats(D),'E',stats(E),'raw resultant',stats(actual))
print('E is coprime to D; D has multiplicity exactly two in S. Native raw quadratic resultant = -802816 m^4 E, and 112^2*802816 = 10070523904.')
