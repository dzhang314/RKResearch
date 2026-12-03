"""Build common-point equations from literal shifted words, then exhaust the physical residue fibres."""
from math import prod,factorial
from pathlib import Path
from functools import lru_cache
import json
from flint import nmod_poly as P,nmod_mat as A

R=Path(__file__).resolve().parent
cover=json.loads((R.parent/'sdirk-eight-depth-eight-offcentre-common-cubic-phases'/'phases.json').read_text())['covers']['150']

def verify(data):
    p,g,x,y=(data[n]for n in('p','g','x','y'));iv=lambda n:pow(int(n)%p,-1,p)
    t=P([0,1],p);one=P([1],p);G=P(cover,p);assert len(G)==151 and not G(g) and G.derivative()(g)
    def hop(f):return P([0]+[iv(k+1)*int(c)%p for k,c in enumerate(f)],p)-g*f
    def powerhop(f,k):
        for _ in range(k):f=hop(f)
        return f
    def head(u):
        e=g*(1+u);beta=1+2*u-u*u
        return 2*(3*u-2)*(t-e)*hop(one)-2*(4*u-beta*(2-u))*powerhop(one,2)
    def basis(u):
        f=hop(one);z=(t-g*(1+u))*f
        return [powerhop(one,3),hop(z),(t-g*(1+2*u))*z]
    def beta(f,h):
        return sum(int(a)*int(b)*factorial(i)*factorial(j)*iv(factorial(i+j+1))for i,a in enumerate(f)for j,b in enumerate(h))%p
    def interp(values):
        rem=values[:];f=one;r=0*t;i=0
        while rem:
            r+=rem[0]*f;f=f*(t-i)*iv(i+1);i+=1;rem=[(b-a)%p for a,b in zip(rem,rem[1:])]
        return r
    def scalar(x,y):
        z=head(x);b=basis(y);uz=hop(z);vz=hop(uz)
        def det(cols):
            return int(A([[40320*beta(f,h)%p for f in cols]for h in b],p).det())
        return [40320*beta(hop(vz),head(y))*iv(-4)%p,
                det([hop(f)for f in basis(x)])*iv(896*g**6)%p,
                det([uz,vz,t*uz])*iv(7168*g**5)%p]
    @lru_cache(None)
    def sections(x):
        tab=[scalar(x,y)for y in range(4)]
        return [interp(list(row))for row in zip(*tab)]
    def syl(a,b):
        row=lambda q:[int(q[k])for k in reversed(range(4))]
        return int(A([[0]*i+row(q)+[0]*(2-i)for q in (a,b)for i in range(3)],p).det())
    P1,P2=[interp([syl(sections(h)[0],sections(h)[i])*iv(56*g**2)%p for h in range(n+1)])for i,n in [(1,18),(2,36)]]
    assert (len(P1),len(P2))==(19,37) and P1.gcd(P2)==t-x
    m,j,l=sections(x);assert all(q.degree()==3 for q in (m,j,l)) and m.gcd(j).gcd(l)==t-y
    z=head(x);v=head(y);D=beta(powerhop(z,2),v);assert D==data['D']!=0
    c=[g,g*(1+y)%p,g*(1+2*y)%p,(1-beta(t*powerhop(z,2),v)*iv(D))%p,(1-beta(hop(t*hop(z)),v)*iv(D))%p]
    assert c==data['clocks'] and len(set(c))==5
    w=[]
    for j in range(5):
        row=[]
        for i,a in enumerate(c[:j+1]):
            f=one
            for k,h in enumerate(c[:j+1]):
                if i!=k:f=f*(t-h)*iv(a-h)
            row.append(beta(powerhop(f,4-j),hop(z)))
        w.append(row)
    assert w==data['rows']
    matrix=A([row+[0]*(5-len(row))for row in w],p)
    shifted=A([[0]*5]+matrix.tolist()[:4],p)
    taps=(matrix.inv()*shifted).tolist()
    assert [[int(v)for v in r[:i]]for i,r in enumerate(taps)]==data['taps'] and all(not v for i,row in enumerate(taps)for v in row[i:])
    d=[(g*v+sum(int(a)*b for a,b in zip(row,c))-iv(2)*v*v)%p for v,row in zip(c,taps)]
    assert d==data['longDefects'] and sum(a*b*b for a,b in zip(w[-1],d))%p==data['longSquare']!=0
    # Find the unique ordinary second-feed using its undivided equation.
    be=(1+2*x-x*x)%p;k=(4*x-be*(2-x))%p;aa=[q for q in range(p)if(q*k-2*x*(3*x-2))%p==0];assert len(aa)==1
    a=aa[0];h=[0,x,2*x];Y=[0,0,a*x];sd=[(iv(2)+q+s-iv(2)*q*q)%p for q,s in zip(h,Y)]
    assert sd==data['shortDefects'] and all(sd) and be and k
    # For a hypothetical clean third row, solve its three full physical tap equations separately.
    mat=A([[1]*3,h,sd],p);assert int(mat.det())==data['det']!=0
    def raw(w):
        U=-(1+2*w-w*w)*iv(2)
        q=[int(i[0]) for i in (mat.inv()*A([[w],[U],[0]],p)).tolist()]
        return (2*sum(u*v*v for u,v in zip(q,h))-sum(u*v for u,v in zip(q,Y))-w*sum(u*v for u,v in zip(q,h)))%p
    B=interp([raw(w)for w in range(4)]);assert list(map(int,B))==data['B'] and all(int(B(w))==raw(w)for w in range(p))
    grid=range(8);V=A([[v**i for v in grid]for i in range(8)],p)
    weight=[int(r[0])for r in (V.inv()*A([[iv(i+1)]for i in range(8)],p)).tolist()]
    mu=[sum(a*z**j*prod(z-(1-h)for h in c)for z,a in zip(grid,weight))%p for j in range(3)];assert mu==data['mu']
    reduced=[[int(((t**i)%B)[a])for a in range(3)]for i in range(4)]
    t00=(mu[2]-2*g*mu[1]+g*g*mu[0])%p;t10=(-g*mu[1]+g*g*mu[0])%p;t11=g*g*mu[0]%p
    T=[(0,0,t00),(1,0,t10),(0,1,t10),(1,1,t11)]
    # Columns are multiplication on Fp[r,s]/(B(r),B(s)) in the independent product basis.
    mat=A([[sum(v*reduced[i+l][a]*reduced[j+m][b]for l,m,v in T)%p
            for i in range(3)for j in range(3)]for a in range(3)for b in range(3)],p)
    norm=int(mat.det());assert norm and norm*pow(int(B[3]),6,p)%p==data['norm']
    print('p',p,'rebuilt original 18/36-degree short sections and the three long cubics from literal words; checked five genuine row/column pivots and square',data['longSquare'],'all',p,'third-row residuals; complete nine-dimensional clean-pair multiplication determinant',norm)

if __name__=='__main__':
    for row in json.loads((R/'places.json').read_text()):verify(row)
    print('Both independent full algebra checks allow all short third-clock repetitions, any zero individual masses, and either physical placement.')
