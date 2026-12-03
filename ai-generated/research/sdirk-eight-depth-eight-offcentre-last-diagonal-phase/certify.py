"""Original phase fibres, physical five-site reads, and collision-safe short clean-node norm."""
from pathlib import Path
import argparse,json
from flint import nmod_poly as N
from math import prod

R=Path(__file__).resolve().parent
rank=json.loads((R.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
phase=json.loads((R.parent/'sdirk-eight-depth-eight-offcentre-common-cubic-phases'/'phases.json').read_text())

def operands(p,g,m,x=None):
    terms=m[0];n=max(j if x is None else k for(i,j,k),v in terms);out=[0]*(n+1)
    for(i,j,k),v in terms:
        e=j if x is None else k
        out[e]=(out[e]+(1 if x is None else pow(x,j,p))*v*pow(g,i,p))%p
    return N(out,p)

def solve(matrix,target,p):
    n=len(matrix);a=[[v%p for v in row]+[v%p]for row,v in zip(matrix,target)]
    for i in range(n):
        j=next(j for j in range(i,n)if a[j][i]);a[i],a[j]=a[j],a[i]
        u=pow(a[i][i],-1,p);a[i]=[x*u%p for x in a[i]]
        for j,row in enumerate(a):
            if j!=i:
                t=row[i];a[j]=[(v-t*w)%p for v,w in zip(row,a[i])]
    return [row[-1]for row in a]

def run(p,g):
    iv=lambda z:pow(int(z)%p,-1,p)
    G=N(phase['covers']['150'],p);assert G.degree()==150 and not G(g) and G.derivative()(g)
    ps=[operands(p,g,t)for t in rank['projections']];assert [q.degree()for q in ps]==[18,36]
    h=ps[0].gcd(ps[1]);assert h.degree()==1;x=(-int(h[0])*iv(h[1]))%p
    mjl=[operands(p,g,t,x)for t in rank['forms']];assert [q.degree()for q in mjl]==[3,3,3]
    h=mjl[0].gcd(mjl[1]).gcd(mjl[2]);assert h.degree()==1;y=(-int(h[0])*iv(h[1]))%p
    S=N([0,1],p);I=lambda f:int(f.integral()(1));hop=lambda f:f.integral()-g*f
    def head(v):return 2*g*g*v*v*(v-1)-2*g*v*(2*v-1)*(v-2)*S+(v-1)**2*(v-2)*S**2
    def W(word):
        f=head(x)
        for ch in word:f=hop(f)if ch=='N'else S*f
        return I(head(y)(1-S)*f)
    D=W('NN');assert D
    a=W('NCN')*iv(D)%p;b=W('NNC')*iv(D)%p
    c=[g,g*(1+y)%p,g*(1+2*y)%p,(1-b)%p,(1-a)%p];assert len(set(c))==5
    def moment(j,k):
        f=S**k
        for _ in range(4-j):f=hop(f)
        return I(hop(head(x))(1-S)*f)
    w=[solve([[v**k for v in c[:j+1]]for k in range(j+1)],[moment(j,k)for k in range(j+1)],p)for j in range(5)]
    taps=[[]];assert all(r[-1]for r in w)
    for j in range(1,5):
        taps.append([(w[j-1][k]-sum(w[j][i]*taps[i][k]for i in range(k+1,j)))*iv(w[j][j])%p for k in range(j)])
    assert all((g+sum(r)-v)%p==0 for r,v in zip(taps,c))
    d=[(g*v+sum(q*t for q,t in zip(row,c))-iv(2)*v*v)%p for row,v in zip(taps,c)]
    assert sum(q*t for q,t in zip(w[4],d))%p==0
    square=sum(q*t*t for q,t in zip(w[4],d))%p;assert square
    beta=(1+2*x-x*x)%p;k=(4*x-beta*(2-x))%p;assert beta and x and k
    feed=2*x*(3*x-2)*iv(k)%p
    d0=iv(2);d1=beta*d0%p;d2=(d0+2*x-2*x*x+feed*x)%p;assert d0 and d1 and d2
    det=x*x*(feed-x)%p;assert det==x*((d2-d0)-2*(d1-d0))%p and det
    v=-(1+2*S-S**2)*iv(2);rhs=-S*iv(2)
    t1=(v*(d2-d0)-2*x*rhs)*iv(det);t2=(x*rhs-(d1-d0)*v)*iv(det)
    B=2*x*x*t1+(8*x*x-feed*x)*t2-S*v
    assert B.degree()==3 and int(B[3])==(-iv(2))%p
    site=N([1],p)
    for j in c:site*=S-(1-j)
    mu=[I(site*S**j)for j in range(3)]
    # T(r,s)=m2-g(2+r+s)m1+g^2(1+r)(1+s)m0 is affine in s.
    q0=mu[2]-g*(2+S)*mu[1]+g*g*(1+S)*mu[0]
    q1=-g*mu[1]+g*g*(1+S)*mu[0]
    # Padded resultant, even when q1 evaluates to zero (no division by q1).
    inner=-sum((int(B[j])*(-q0)**j*q1**(3-j)for j in range(4)),N([],p))
    result=int(B.resultant(inner))
    assert result!=0 and inner.degree()==3
    print('p,g,x,y',p,g,x,y,'complete P,S and M,J,L gcds linear, degrees 18,36 and 3,3,3; unscaled D',D,'long clocks',c,'pivots',[z[-1]for z in w],'true square',square)
    print('p',p,'short first three defects',[d0,d1,d2],'beta,feed,unit determinant',[beta,feed,det],'all clean-root cubic',list(map(int,B)),'late moments',mu,'nested resultant',result)
    return dict(p=p,g=g,x=x,y=y,D=D,clocks=c,rows=w,taps=taps,longDefects=d,longSquare=square,shortDefects=[d0,d1,d2],beta=beta,feed=feed,det=det,B=list(map(int,B)),mu=mu,inner=list(map(int,inner)),norm=result)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--emit',action='store_true');ns=ap.parse_args()
    vals=[run(73,64),run(83,45)]
    j=json.dumps(vals,sort_keys=True,separators=(',',':'))+'\n';dst=R/'places.json'
    if ns.emit:dst.write_text(j)
    else:assert dst.read_text()==j
    print('Both complete places contradict the long physical square or, in the undetected ordinary short direction, seven-node quadrature for every clean-root pair, including repetitions.')
