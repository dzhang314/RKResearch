"""Construct the four original characteristic-zero algebras and their quadratic-mark square witnesses."""
from pathlib import Path
from math import factorial
import hashlib,json,lzma,sys
from flint import fmpq as F,fmpq_poly as P,fmpz_poly as Z
r=Path(__file__).resolve().parent
sys.path.insert(0,str(r.parent/'sdirk-eight-depth-nine-delayed-head-rational-certificates'))
from rational import algebras,record
tab=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/original.json').read_text())

def trim(v):
    v=list(v)
    while v and not v[-1]:v.pop()
    return v
def add(a,b):
    return trim([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def scale(t,a):return trim([t*v for v in a])
def times(a,b):
    z=[0]*max(0,len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return trim(z)
def sub(a,b):return add(a,scale(-1,b))
def evaluate(p,x):
    a=type(x)(0)
    for v in reversed(p):a=a*x+v
    return a
def product(A,one):
    p=[one]
    for b in A:p=times(p,b)
    return p
def bezout(a,b,one):
    p,q=a,b;s,t=[one],[];u,v=[],[one]
    while q:
        div=[];rem=p;inv=q[-1].inv()
        while len(rem)>=len(q):
            k=len(rem)-len(q);d=[type(one)(0)]*k+[rem[-1]*inv]
            div=add(div,d);rem=sub(rem,times(d,q))
        p,q=q,rem;s,t=t,sub(s,times(div,t));u,v=v,sub(u,times(div,v))
    assert len(p)==1
    z=p[0].inv();s,u=scale(z,s),scale(z,u)
    assert add(times(s,a),times(u,b))==[one]
    return [s,u]
def factor_phase(x):
    t=tab['projections'][1][0];p=Z([sum(a*x**j for (i,j,k),a in t if i==n)for n in range(43)])
    divs=p.factor()[1]
    f3=next(f for f,e in divs if f.degree()==3);f12=next(f for f,e in divs if f.degree()==12)
    buf=Z([0,1])**({1:12,2:24}[x])*f3**2*f12
    assert p*buf.leading_coefficient()==buf*p.leading_coefficient()
    return [list(map(int,t))for t in (f3,f12)]
def original(x,G):
    A,extension=algebras(G,[])
    def restriction(j):
        t=tab['forms'][j][0];sz=max(i for (i,_,_),_ in t)+1
        return [A(P([sum(v*x**l for (i,l,k),v in t if i==n and k==p)for n in range(sz)])) for p in range(4)]
    m,l=restriction(0),restriction(2);Q=[m[3]*l[i]-l[3]*m[i]for i in range(3)]
    z=Q[2].inv();piv=[record(z.v)];Q=[v*z for v in Q]
    if len(G)==4:h=Q
    else:
        v=[m[i]-(m[3]*Q[i-1]if i else A(0)) for i in range(3)];t=[v[i]-v[2]*Q[i]for i in range(2)]
        z=t[1].inv();piv.append(record(z.v));h=[t[0]*z,A(1)]
    T=extension(h);g=T(A(P([0,1])));y=T(A(0),A(1));one=T(1);zero=T(0)
    for t in (m,l):assert evaluate([T(v)for v in t],y)==0
    def head(v):return [2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),(v-1)**2*(v-2)]
    def hop(p):
        v=[zero]*(len(p)+1)
        for i,t in enumerate(p):v[i]-=g*t;v[i+1]+=t*F(1,i+1)
        return v
    def ip(p,q):
        return sum((v*w*F(factorial(i)*factorial(j),factorial(i+j+1))for i,v in enumerate(p)for j,w in enumerate(q)),zero)
    a=head(T(x));b=head(y);n=hop(a);nn=hop(n);D=ip(nn,b);I=D.inv()
    assert ip(hop(nn),b)==0
    first,middle,last=[ip(v,b)*I for v in [hop(hop([zero]+a)),hop([zero]+n),[zero]+nn]]
    assert first==g*(3-x) and last==2*middle-first
    ten=[g*(1+i*x)for i in range(4)]+[first,middle,last,1-g-2*g*y,1-g-g*y,1-g]
    rep=2-x;assert ten[4]==ten[rep]
    cs=ten[:4]+ten[5:];a=cs[rep];e=[i for i in range(4)if i!=rep];unknown=[i for i in range(4,9)]
    V=one
    for i,c in enumerate(cs):
        for j in range(i):V*=c-cs[j]
    vi=V.inv();den=[];masses=[]
    for i,c in enumerate(cs):
        p=product(([-z,one]for j,z in enumerate(cs)if j!=i),one)
        den.append(evaluate(p,c));masses.append(sum((v*F(1,j+1)for j,v in enumerate(p)),zero))
    di={i:g*g*(1+i*x*(2-x))for i in e}
    # Interpolate the two coefficient profiles of the true numerator H at three singletons.
    intercept=[];slope=[]
    for i in e:
        l=product(([-cs[j],one]for j in e if j!=i),one)
        s=di[i]/evaluate(l,cs[i]);intercept=add(intercept,scale(s*masses[i],l));slope=add(slope,scale(s,l))
    H=[[evaluate(intercept,c),evaluate(slope,c)]for c in cs];W=[[m,one]for m in masses]
    square=[]
    for k in range(2):
        v=[];pu=product((W[i]for i in unknown),one)
        for i in e:
            v=add(v,scale((cs[i]-a)*cs[i]**k*di[i]**2/den[i],times(W[i],pu)))
        for i in unknown:
            rest=product((W[j]for j in unknown if j!=i),one)
            v=add(v,scale((cs[i]-a)*cs[i]**k/den[i],times(times(H[i],H[i]),rest)))
        assert len(v)==6;square.append(v)
    bz=bezout(*square,one);beta=g**2*(1+2*y-y*y);sep=masses[-2]-masses[-1]
    def cell(t):return [record(t.a.v),record(t.b.v)]
    def arr(t):return [cell(a)for a in t]
    assert V*vi==D*I==beta*beta.inv()==sep*sep.inv()==one
    out=dict(x=x,G=G,h=[record(c.v)for c in h],baseInv=piv,stampInv=cell(I),clock=arr(ten),vandInv=cell(vi),
             mass=arr(masses),H=[arr(t)for t in H],square=[arr(t) for t in square],bez=[arr(t)for t in bz],
             betaInv=cell(beta.inv()),offsetInv=cell(sep.inv()))
    print('shift',x,'deg',len(G)-1,'opposite',len(h)-1,': all nine labels separated; two quintics, cofactor degrees',*(len(t)-1 for t in bz),'; true squared sum Bezout 1; opposite beta and two-weight offset units.')
    return out

if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    data=[original(x,f)for x in (1,2)for f in factor_phase(x)]
    raw=(json.dumps(data,separators=(',',':'))+'\n').encode();p=r/'witness.json.xz'
    if sys.argv[1:]==['--emit']:p.write_bytes(lzma.compress(raw,preset=6))
    else:assert not sys.argv[1:]
    assert lzma.decompress(p.read_bytes())==raw
    print('Four full quotient algebras, ranks 6,12,6,12; no field embedding, finite prime, individual weight inverse, or reconstructed suffix matrix.')
    print('Decompressed SHA256:',hashlib.sha256(raw).hexdigest())
