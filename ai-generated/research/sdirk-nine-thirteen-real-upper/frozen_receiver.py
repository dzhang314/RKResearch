#!/usr/bin/env python3
"""Exact F193 rank certificate for one frozen order-nine seed's pure +3 lift."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json
import sys

p, q, z = 193, 143, 172
raw = gzip.decompress(Path(sys.argv[1]).read_bytes())
assert sha256(raw).hexdigest() == '824794a915237949399e5a13d270235c8a8bb07c18bb674e612da890115dda40'
data = json.loads(raw)


def full_trace(data, report=True, signed=False, terminal_cuts=False):
    from functools import reduce
    from math import comb, gcd, lcm
    D8,C3=data['field']
    U=[]
    for j,x in enumerate(D8):
        a,b=divmod(7*x,7**j)
        assert not b
        U.append(a)
    assert U[-1]==C3[-1]==1
    class F:
        __slots__=('v','d')
        def __init__(self,v,d=1):
            if isinstance(v,int):v=[v]+[0]*23
            if d<0:v=[-a for a in v];d=-d
            g=reduce(gcd,v,d)
            self.v=tuple(a//g for a in v);self.d=d//g
        def __bool__(self):return any(self.v)
        def __neg__(self):return F([-a for a in self.v],self.d)
        def __add__(self,o):
            if isinstance(o,int):o=F(o)
            g=gcd(self.d,o.d);a=o.d//g;b=self.d//g
            return F([a*x+b*y for x,y in zip(self.v,o.v)],self.d*a)
        __radd__=__add__
        def __sub__(self,o):return self+-o
        def __mul__(self,o):
            if isinstance(o,int):return F([a*o for a in self.v],self.d)
            v=[(i%8,i//8,x)for i,x in enumerate(self.v)if x]
            w=[(i%8,i//8,x)for i,x in enumerate(o.v)if x]
            t=[[0]*15 for _ in range(5)]
            for i,j,x in v:
                for k,r,y in w:t[j+r][i+k]+=x*y
            for j in range(4,2,-1):
                for k in range(3):
                    for i,x in enumerate(t[j]):t[j-3+k][i]-=C3[k]*x
            for j in range(3):
                for i in range(14,7,-1):
                    for k in range(8):t[j][i-8+k]-=U[k]*t[j][i]
            return F([x for r in t[:3]for x in r[:8]],self.d*o.d)
        __rmul__=__mul__
    def read(a):
        d=lcm(*(v[0]*7**(len(v)-2)for v in a if len(v)>1))
        return F([(v[j+1]*d//(v[0]*7**j) if j<len(v)-1 else 0)for v in a for j in range(8)],d)
    A=[list(map(read,row))for row in data['N']]
    bs=[list(map(read,b))for b in data['clock_blocks']]
    assert list(map(len,bs)) == [1,2,2,1,2,2,2,1]
    one=F(1);nil=F(0)
    x=[t for b in bs for t in ([b[0]+1]if len(b)==1 else [one,one])]
    def prod(v,w):
        i=0;ret=[]
        for block in bs:
            if len(block)==1:ret.append(v[i]*w[i])
            else:
                P,S=block;a,b=v[i:i+2];c,d=w[i:i+2];e=b*d
                ret += [a*c-P*e,a*d+b*c+S*e]
            i+=len(block)
        return ret
    def action(v):
        return [v[i]+sum((a*b for a,b in zip(row,v)if a and b),nil) for i,row in enumerate(A)]
    assert not any(a-b for a,b in zip(x,action([t for b in bs for t in ([one]if len(b)==1 else [one,nil])])))
    x2=prod(x,x);x3=prod(x,x2)
    D2=[2*a-b for a,b in zip(action(x),x2)]
    D3=[3*a-b for a,b in zip(action(x2),x3)]
    assert [i+1 for i,a in enumerate(D2) if a] == [1]
    assert [i+1 for i,a in enumerate(D3) if a] == [1,3,6]
    # In the first physical pair D3 is a nonzero multiple of h.
    # Distinct roots of h²-Sh+P are nonzero when P != 0.
    P,S=bs[1]
    assert P and S*S-4*P
    s0,s1=bs[0][0],bs[3][0]
    assert s1-s0 and all(v*v-S*v+P for v in (s0,s1))
    if report:
        print('D2 only at old row 1; D3 nonzero at old rows 2, 3 and 6, zero off 1, 2, 3, 6')
    powers=[[t for b in bs for t in ([one]if len(b)==1 else [one,nil])],x,x2,x3]
    for j in range(3,5):powers.append(prod(x,powers[-1]))
    D4=[4*a-b for a,b in zip(action(powers[3]),powers[4])]
    D4X=prod(x,D4)
    T=F([2,1]+[0]*22)
    Tp=[one]
    for i in range(5):Tp.append(Tp[-1]*T)
    def leg(m):
        coef=[(-1)**(m-j)*comb(m,j)*comb(m+j,j)*Tp[m-j] for j in range(m+1)]
        return [sum((a*b for a,b in zip(coef,col)),nil) for col in zip(*powers[:m+1])]
    L4,L5=leg(4),leg(5)
    chosen=[i for i in range(13) if i not in (0,1,2,5)]
    test=[[D4[i],L4[i],L5[i],D4X[i]]for i in chosen]
    def det(a,b,c): # columns, length 3
        return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    mat=[test[i]for i in (0,1,2)]
    a,b,c,d=map(list,zip(*mat))
    dem=det(a,b,c)
    assert dem, 'chosen 3x3 minor degenerate'
    u,v,w=det(d,b,c),det(a,d,c),det(a,b,d)
    assert v, 'Legendre4 coefficient vanishes'
    for j,(a,b,c,d) in enumerate(test):
        assert not (dem*d-u*a-v*b-w*c), ('rational graph fails old place',chosen[j]+1)
    if report:
        print('nine old rows: exact (x-eta)D4 = alpha J4 + beta J5 with alpha nonzero')

    if signed:
        densities = [list(map(read, row)) for row in data['b']]
        for i,(block, weight) in enumerate(zip(bs,densities)):
            if i in (0,1,3):
                assert not any(weight)
            elif len(block)==1:
                assert weight[0]
            else:
                P,S=block
                a,b=weight
                assert a*a+S*a*b+P*b*b
        def trace_dual(y):
            row=[]
            j=0
            for block in bs:
                if len(block)==1:
                    row.append(y[j])
                else:
                    P,S=block
                    a,b=y[j:j+2]
                    row += [2*a+S*b,S*a+(S*S-2*P)*b]
                j+=len(block)
            return row
        density=[a for row in densities for a in row]
        omega=trace_dual(density)
        unit=powers[0]
        expected=trace_dual(prod([T*a-b for a,b in zip(unit,x)],density))
        actual=[a+sum((aa*row[j] for aa,row in zip(omega,A) if aa and row[j]),nil)
                for j,a in enumerate(omega)]
        assert not any(a-b for a,b in zip(actual,expected))
        assert not (x[-1]-(T-1))
        print('archived signed D(1) and terminal normalized clock verified exactly')

        def fixed_place(p0,q0,z0):
            uq=7*q0%p0
            def ev(a,t):
                y=0
                for c in reversed(a):
                    y=(t*y+c)%p0
                return y
            for f,r in ((U,uq),(C3,z0)):
                assert not ev(f,r) and ev([j*a for j,a in enumerate(f) if j],r)
            def red(a):
                return sum(c*pow(uq,j%8,p0)*pow(z0,j//8,p0) for j,c in enumerate(a.v))*pow(a.d,-1,p0)%p0
            di=pow(red(dem),-1,p0)
            eta,aa,bb=(red(a)*di%p0 for a in (u,v,w))
            D=red(T)
            def leg_poly(m):
                return [(-1)**(m-j)*comb(m,j)*comb(m+j,j)*pow(D,m-j,p0)
                        for j in range(m+1)]
            l4,l5=leg_poly(4)+[0],leg_poly(5)
            Q=[(aa*v+bb*w)%p0 for v,w in zip(l4,l5)]
            assert aa and ev(Q,eta)
            x,b,delta=[],[],[]
            start=0
            for block,weight in zip(bs,densities):
                z=list(map(red,block))
                roots=z if len(z)==1 else [h for h in range(p0) if (h*h-z[1]*h+z[0])%p0==0]
                assert len(roots)==len(z)
                x.extend((h+1)%p0 for h in roots)
                b.extend(ev(list(map(red,weight)),h) for h in roots)
                defect=list(map(red,D4[start:start+len(z)]))
                delta.extend(ev(defect,h) for h in roots)
                start+=len(z)
            assert len(set(x))==13 and eta not in [x[i] for i in chosen]
            if p0==193:
                assert eta not in x
            assert x[-1]==(D-1)%p0
            assert all(bool(w)==(i in chosen) for i,w in enumerate(b))
            assert all(((x[i]-eta)*delta[i]-ev(Q,x[i]))%p0==0 for i in chosen)
            return D,eta,Q,x,b,delta,chosen

        place193=fixed_place(193,143,172)
        print('distinct old live clocks and old graph pole units verified')
        if terminal_cuts:
            print('all 13 old clocks distinct from the graph pole')
            terminal_replay(193,place193,subset=True)
            terminal_replay(983,fixed_place(983,618,835))
    return dem,u,v,w

def five_mark_causal():
    from fractions import Fraction
    from itertools import combinations
    from math import comb, isqrt
    from real import Box as ArchiveBox, vals

    class Box:
        S = 2**180

        def __init__(self, a=0, b=None):
            if isinstance(a, Box):
                self.a, self.b = a.a, a.b
                return
            if isinstance(a, ArchiveBox):
                a, b = a.a, a.b
            a = Fraction(a)
            b = a if b is None else Fraction(b)
            self.a = a.numerator*self.S//a.denominator
            self.b = -(-b.numerator*self.S//b.denominator)

        @classmethod
        def raw(cls, a, b):
            v = cls.__new__(cls)
            v.a, v.b = a, b
            return v

        def __add__(self, b):
            b = Box(b)
            return Box.raw(self.a+b.a, self.b+b.b)

        __radd__ = __add__

        def __neg__(self):
            return Box.raw(-self.b, -self.a)

        def __sub__(self, b):
            return self + (-Box(b))

        def __rsub__(self, b):
            return -self+b

        def __mul__(self, b):
            b = Box(b)
            p = [a*c for a in (self.a, self.b) for c in (b.a, b.b)]
            return Box.raw(min(p)//self.S, -(-max(p)//self.S))

        __rmul__ = __mul__

        def __truediv__(self, b):
            b = Box(b)
            assert b.a*b.b > 0
            return self*Box.raw(self.S**2//b.b, -(-self.S**2//b.a))

    def style(v):
        return [v.a*10**6//v.S, -(-v.b*10**6//v.S)]

    def prod(xs):
        r = Box(1)
        for z in xs:
            r = r*z
        return r

    def mul(a, b):
        out = [Box(0)]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] = out[i+j]+x*y
        return out

    def add(a, b):
        return [a[i]+b[i] if i < len(a) and i < len(b)
                else (a[i] if i < len(a) else b[i])
                for i in range(max(len(a), len(b)))]

    def val(a, x):
        y = Box(0)
        for z in reversed(a):
            y = x*y+z
        return y

    def hull(xs):
        a = [Box(1)]
        for x in xs:
            a = mul(a, [-x, Box(1)])
        return a

    ga, _, read0, model_data = vals()
    assert model_data == data
    scale = Box(1)/Box(ga)
    read = lambda c: Box(read0(c))
    blocks = [list(map(read, row)) for row in data['clock_blocks']]
    weights = [list(map(read, row)) for row in data['b']]
    assert all(not any(c[1:]) for i in (0, 1, 3) for a in data['b'][i] for c in a)
    power = [prod([scale]*j) for j in range(10)]

    def I(a):
        return sum(z*power[j]/(j+1) for j, z in enumerate(a))

    def leg(m):
        return [(-1)**(m-j)*comb(m,j)*comb(m+j,j)*power[m-j] for j in range(m+1)]

    def field_box(a):
        return read([[a.d]+[a.v[8*k+j]*7**j for j in range(8)] for k in range(3)])

    den,n_eta,n4,n5 = map(field_box,full_trace(data, report=False))
    eta, alpha, beta = n_eta/den,n4/den,n5/den
    qc = add([alpha*z for z in leg(4)], [beta*z for z in leg(5)])
    Q0 = val(qc,eta)
    x, b0 = [], []
    for block, mass in zip(blocks,weights):
        if len(block) == 1:
            h = block
        else:
            pp, ss = block
            disc = ss*ss-4*pp
            assert disc.a>0
            z = Box.raw(isqrt(disc.a*disc.S), isqrt(disc.b*disc.S)+1)
            h = [(ss-z)/2,(ss+z)/2]
        x += [1+y for y in h]
        b0 += [mass[0]+(mass[1]*y if len(block) == 2 else Box(0)) for y in h]
    live = [3,4,6,7,8,9,10,11,12]
    old = [6,11,12]  # replica clock and two changed rows, zero-based
    r,s,t = [x[i] for i in old]
    G = hull(x[i] for i in live)
    V = hull(x[i] for i in old)
    Vp = {i:prod(x[i]-x[j] for j in old if j!=i) for i in old}
    Gp = {i:prod(x[i]-x[j] for j in live if j!=i) for i in live}
    C = -alpha*power[8]/630
    L = I(G)
    K = C*val(G,eta)/(Q0*val(V,eta))
    d = {i:val(qc,x[i])/(x[i]-eta) for i in live}

    def low_data(k):
        w_eta = K/(val(G,eta)*(k-eta))
        w_k = (L-K/(k-eta))/val(G,k)
        mass = {i:b0[i]-(L+K/(eta-x[i]))/((k-x[i])*Gp[i]) for i in live}
        e = {i:C/((x[i]-eta)*(x[i]-eta)*(x[i]-k)*Vp[i]) for i in old}
        ek = C/((k-eta)*(k-eta)*val(V,k))
        delta = {i:d[i]+(e[i]/mass[i] if i in (11,12) else Box(0)) for i in live}
        d_k = val(qc,k)/(k-eta)+ek/w_k
        d_eta = -(sum(mass[i]*d[i] for i in live)+sum(e.values())+w_k*d_k)/w_eta
        a,b = w_eta*d_eta*d_eta,w_k*d_k*d_k
        z = {i:mass[i]*delta[i]*delta[i] for i in live}
        F = (eta-r)*a+(k-r)*b+sum((x[i]-r)*z[i] for i in live if i!=6)
        U0 = a+b+sum(z.values())+2*d[6]*e[6]
        v = -e[6]*e[6]/U0
        assert v.a>0
        E = {i:e[i]*(x[i]-eta)/mass[i] for i in (11,12)}
        return F,E,ek*(k-eta)/w_k,d_eta

    lo,hi = Fraction(32268153143,8388608000),Fraction(1032580900577,268435456000)
    assert low_data(Box(lo))[0].b<0<low_data(Box(hi))[0].a
    k = Box(lo,hi)
    _,E,E_k,d_eta = low_data(k)
    new = [r,eta,k]
    G7 = hull(x[i] for i in live if i not in (11,12))
    G6 = hull(x[i] for i in live if i not in (10,11,12))
    der = lambda a: [j*y for j,y in enumerate(a) if j]
    Q1 = val(der(qc),eta)

    def interp(data):
        q = [Box(0)]*3
        for j,(z,y) in enumerate(data):
            others = [u for i,(u,_) in enumerate(data) if i!=j]
            den = (z-others[0])*(z-others[1])
            q = add(q,[a*y/den for a in hull(others)])
        return q

    def q_for(F, which):
        m = len(which)
        qe = val(F,eta)/Q0
        data = [(eta,qe)]
        for j in [11,12][:max(0,2-m)]:
            data.append((x[j],-val(F,x[j])/E[j]))
        if 0 in which:
            data.append((r,Box(0)))
        if 2 in which:
            data.append((k,-val(F,k)/E_k))
        if 1 not in which:
            assert len(data)==3
            return interp(data)
        dq = (val(der(F),eta)+qe*(d_eta-Q1))/Q0
        if len(data)==2:
            z,y = data[1]
            c = (y-qe-dq*(z-eta))/((z-eta)*(z-eta))
            return [qe-dq*eta+c*eta*eta,dq-2*c*eta,c]
        assert m==3
        q = interp(data)
        return q,val(der(q),eta)-dq

    def check(which):
        m = len(which)
        if m<3:
            F,q = G7,q_for(G7,which)
        else:
            XG6 = [Box(0)]+G6
            q0,h0 = q_for(G6,which)
            q1,h1 = q_for(XG6,which)
            a = -h1/h0
            print('all-new-prefix Hermite coefficient (millionths):',style(h0))
            F,q = add(XG6,[a*x for x in G6]),[v+a*u for u,v in zip(q0,q1)]
        f = add(F,[-z for z in mul(q,qc)])
        p = [Box(0)]*7
        p[-1] = f[-1]
        for j in range(5,-1,-1):
            p[j] = f[j+1]+eta*p[j+1]
        Jp = [Box(0)]+[a/(j+1) for j,a in enumerate(p)]
        names = ['replica','pole','moving']
        remaining_new = [(names[i],z) for i,z in enumerate(new) if i not in which]
        remaining_old = [('old11',x[10]),('old12',s),('old13',t)][3-m:]
        remaining = remaining_old+remaining_new
        assert len(remaining)==3
        possible = remaining_old[:1]+remaining_new
        out = []
        for name,_ in possible:
            P = hull(x for u,x in remaining if u!=name)
            value = I(mul(P,add(Jp,[-a for a in p])))
            assert value.a*value.b>0
            out.append((name,style(value)))
        print('new prefix',tuple(names[i]for i in which),'row 14:',out)
        return len(out)

    print('certified fixed five-mark root bracket:',lo,hi)
    assert sum(check(c) for m in range(4) for c in combinations(range(3),m))==19



def terminal_replay(p, place, subset=False):
    """Old-clock subset guard and finite-free units for the terminal cuts."""
    D,eta,Q,x,b,D4,active=place

    def trim(a):
        while len(a)>1 and not a[-1]:a.pop()
        return a

    def add(a,b):
        return trim([((a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0))%p
                     for i in range(max(len(a),len(b)))])
    def sub(a,b):
        return add(a,[-z for z in b])
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%p
        return trim(out)
    def scale(a,c):
        return [(z*c)%p for z in a]
    def val(a,t):
        y=0
        for x in reversed(a):
            y=y*t+x
            if isinstance(y,int):y%=p
        return y
    def polyprod(a):
        r=[1]
        for t in a:r=mul(r,[-t,1])
        return r
    def prodi(a):
        r=1
        for v in a:r=r*v%p
        return r
    def interp(x,y):
        M=[0]
        for j,t in enumerate(x):
            other=x[:j]+x[j+1:]
            d=prodi(t-z for z in other)
            M=add(M,scale(polyprod(other),y[j]*pow(d,-1,p)))
        return M
    def by_linear(a,t):
        # Exact polynomial division by X-t, monic.
        assert len(a)>1
        z=[0]*(len(a)-1)
        z[-1]=a[-1]
        for j in range(len(z)-2,-1,-1):z[j]=(a[j+1]+t*z[j+1])%p
        assert (z[0]*t+a[0])%p==0
        return z
    def cut_J(a):
        return sub([0]+[y*pow(j+1,-1,p)%p for j,y in enumerate(a)],a)
    def I(f):
        z=sum(a*pow(D,j,p)*pow(j+1,-1,p)for j,a in enumerate(f))
        return z%p if isinstance(z,int)else z

    G=polyprod(x[i]for i in active)
    Gprime={i:prodi(x[i]-x[j]for j in active if j!=i)for i in active}
    C=-I([0]*4+Q)%p
    L=I(G)
    Q0=val(Q,eta)



    assert L and C and Q0 and val(G,eta)
    if subset:
        target=-C*val(G,eta)*pow(Q0*L%p,-1,p)%p
        products=[prodi(eta-x[i] for i in I) for I in combinations(active,4)]
        assert len(products)==126 and target not in products
        print('old scalar hull moment nonzero mod 193:',L)
        print('excluded four-old-clock product residue:',target,'out of',len(products),'choices')
        return

    def certificate(s0,t0,last):
        both=t0!=last
        r,s,t=x[12],x[s0],x[t0]
        G7=polyprod(x[i]for i in active if i not in (s0,t0))
        F0=by_linear(G7,r)
        if both:F0=by_linear(F0,x[last])
        K=C*val(G,eta)*pow(Q0*prodi(eta-v for v in (r,s,t))%p,-1,p)%p

        def qvalue(F,i,S,P):
            j=t0 if i==s0 else s0
            # Literal -F(x_i) B_i H'(x_i)/C, canceling P(x_i) before reduction.
            BH=(x[i]-x[j])*(x[i]-r)*(b[i]*(x[i]**2-S*x[i]+P)
                                     -(K+L*(eta-x[i]))*pow(Gprime[i],-1,p))
            return -val(F,x[i])*BH*pow(C,-1,p)%p

        def read6(u,y):
            S,P=(u+y)%p,u*y%p
            q=interp([eta,s,t],[val(G7,eta)*pow(Q0,-1,p)%p,qvalue(G7,s0,S,P),qvalue(G7,t0,S,P)])
            v=by_linear(sub(G7,mul(q,Q)),eta)
            return I(mul(polyprod([r,y]),cut_J(v)))

        def read5(F,S,P):
            q=interp([eta,s],[val(F,eta)*pow(Q0,-1,p)%p,qvalue(F,s0,S,P)])
            v=by_linear(sub(F,mul(q,Q)),eta)
            a=(val(q,t)-qvalue(F,t0,S,P))%p if both else 0
            return a,I(mul([(-r*P)%p,(P+r*S)%p,-(S+r)%p,1],cut_J(v)))

        c0=read6(0,0);cU=(read6(1,0)-c0)%p;cY=(read6(0,1)-c0)%p
        cUY=(read6(1,1)-c0-cU-cY)%p
        assert (c0*cUY-cU*cY)%p
        den=[cU,cUY];num=[-c0,-cY]
        Snum=add([0]+den,num)
        Pnum=[0]+num
        Fs=[F0,[0]+F0]if both else [F0]
        signed=[]
        for F in Fs:
            o=read5(F,0,0);ss=read5(F,1,0);pp=read5(F,0,1)
            signed.append([add(add(scale(den,c),scale(Snum,d-c)),scale(Pnum,e-c))
                           for c,d,e in zip(o,ss,pp)])
        poly=sub(mul(signed[1][0],signed[0][1]),mul(signed[0][0],signed[1][1])) if both else signed[0][1]
        assert len(poly)==(5 if both else 3)
        poly=scale(poly,pow(poly[-1],-1,p))

        def divrem(a,b):
            a=trim(a[:]);b=trim(b[:])
            q=[0]*max(1,len(a)-len(b)+1)
            e=pow(b[-1],-1,p)
            while any(a) and len(a)>=len(b):
                j=len(a)-len(b);c=a[-1]*e%p
                q[j]=c
                for k,v in enumerate(b):a[j+k]=(a[j+k]-c*v)%p
                trim(a)
            return trim(q),a

        class R:
            def __init__(self,a):
                if isinstance(a,R):self.a=a.a
                else:self.a=divrem([a]if isinstance(a,int)else a,poly)[1]
            def __bool__(self):return any(self.a)
            def __add__(self,o):return R(add(self.a,R(o).a))
            __radd__=__add__
            def __neg__(self):return R([-a for a in self.a])
            def __sub__(self,o):return self+-R(o)
            def __rsub__(self,o):return -self+o
            def __mul__(self,o):return R(mul(self.a,R(o).a))
            __rmul__=__mul__
            def inv(self):
                a,b=poly[:],self.a[:];r,s=[0],[1]
                while any(b):
                    q,c=divrem(a,b);a,b=b,c
                    r,s=s,sub(r,mul(q,s))
                assert len(a)==1 and a[0],(s0,t0,last,self.a,a)
                return R(scale(r,pow(a[0],-1,p)))
            def __truediv__(self,o):return self*R(o).inv()
            def __rtruediv__(self,o):return R(o)*self.inv()
            def __pow__(self,n):
                v=R(1)
                for _ in range(n):v=v*self
                return v
        def prod(a):
            v=R(1)
            for u in a:v=v*u
            return v
        def rmul(a,b):
            out=[R(0)]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):out[i+j]=out[i+j]+x*y
            return out
        def radd(a,b):
            return [(a[i]if i<len(a)else R(0))+(b[i]if i<len(b)else R(0))
                    for i in range(max(len(a),len(b)))]
        def rinterp(nodes,vals):
            q=[R(0)]*len(nodes)
            for j,z in enumerate(nodes):
                rest=[v for i,v in enumerate(nodes)if i!=j]
                a=vals[j]/prod(z-u for u in rest)
                q=radd(q,[a*b for b in polyprod(rest)])
            return q
        def rdivide(a,t):
            p=[R(0)]*(len(a)-1)
            p[-1]=a[-1]
            for i in range(len(p)-2,-1,-1):p[i]=a[i+1]+t*p[i+1]
            assert not (p[0]*t+a[0])
            return p
        def read(p,mask):
            a=radd([R(0)]+[c/(j+1)for j,c in enumerate(p)],[-c for c in p])
            return I(rmul(a,mask))
        y=R([0,1]);u=(-c0-cY*y)/(cU+cUY*y)
        (y-eta).inv();(u-eta).inv()
        Au=(K-L*(u-eta))/(y-u);Ay=L-Au
        wu,wy=Au/val(G,u),Ay/val(G,y)
        mass={i:b[i]-(K+L*(eta-x[i]))/((u-x[i])*(y-x[i])*Gprime[i])for i in active}
        H=[r,s,t,u,y]
        E=[C/(prod(v-w for j,w in enumerate(H)if j!=i)*m)
           for i,(v,m)in enumerate(zip(H,[1,mass[s0],mass[t0],wu,wy])) if i]
        Es,Et,Eu,Ey=E
        delta={i:R(D4[i])for i in active}
        delta[s0]=delta[s0]+Es/(s-eta);delta[t0]=delta[t0]+Et/(t-eta)
        du,dy=(val(Q,u)+Eu)/(u-eta),(val(Q,y)+Ey)/(y-eta)
        F=(u-r)*wu*du**2+(y-r)*wy*dy**2
        F+=sum((x[i]-r)*mass[i]*delta[i]**2 for i in active if i!=12)
        F.inv()

        # Independent physical-row check: construct q from F(s)/E_s, with
        # E_s using the actual marked mass and H', not the affine formula.
        q=rinterp([eta,s,t],[R(val(G7,eta))/Q0,-val(G7,s)/Es,-val(G7,t)/Et])
        p6=rdivide(radd(G7,[-c for c in rmul(q,Q)]),eta)
        assert all(not (val(p6,x[j])+val(q,x[j])*delta[j]) for j in active)
        P2=[r*y,-(r+y),R(1)]
        assert not read(p6,P2)

        Q5=[]
        for F0 in Fs:
            q=rinterp([eta,s],[R(val(F0,eta))/Q0,-val(F0,s)/Es])
            p5=rdivide(radd(F0,[-c for c in rmul(q,Q)]),eta)
            Q5.append((p5,q))
        if both:
            a,b0=[val(p5,t)+val(q,t)*delta[t0]for p5,q in Q5]
            p5=radd([b0*v for v in Q5[0][0]],[-a*v for v in Q5[1][0]])
            q=radd([b0*v for v in Q5[0][1]],[-a*v for v in Q5[1][1]])
            # The unchanged old12 stage uses its original D4, not a modified value.
            assert not (delta[last]-D4[last])
        else:
            p5,q=Q5[0]
        assert all(not (val(p5,x[j])+val(q,x[j])*delta[j])
                   for j in active if j not in (last,12))
        P3=rmul([-r,R(1)],rmul([-u,R(1)],[-y,R(1)]))
        assert not read(p5,P3)
        return True


    counts=[0,0]
    # The indices of the two residue roots of the old11/12 block
    # are not their physical order. Test either image of old12.
    for t in (10,11):
        early=[3,4,6,7,8,9,21-t]
        for s in early:
            assert certificate(s,t,t)
            counts[0]+=1
        for s,u in combinations(early,2):
            assert certificate(s,u,t)
            counts[1]+=1
    assert counts==[14,42]
    print('fixed place 983: literal prefix/causal evaluations, pole offsets, leading and square units')
    print('second-change old12 / both-earlier specializations:',*counts)


if sys.argv[2:] == ['--five-mark-causal']:
    five_mark_causal()
    raise SystemExit

if sys.argv[2:] == ['--terminal-cuts']:
    full_trace(data, report=False, signed=True, terminal_cuts=True)
    raise SystemExit

if sys.argv[2:] == ['--signed-terminal']:
    full_trace(data, report=False, signed=True)
    raise SystemExit

if sys.argv[2:] == ['--full-trace']:
    full_trace(data)
    raise SystemExit


def horner(xs, t):
    out = 0
    for x in reversed(xs):
        out = (out*t+x) % p
    return out


D8, C3 = data['field']
assert not horner(D8, q) and not horner(C3, z)
def read(A):
    return horner([horner(a[1:], q)*pow(a[0], -1, p) % p for a in A], z)


blocks = [list(map(read, b)) for b in data['clock_blocks']]
assert list(map(len, blocks)) == [1, 2, 2, 1, 2, 2, 2, 1]
N = [list(map(read, row)) for row in data['N']]
n = 13
assert len(N) == n and all(len(row) == n for row in N)
assert (7*q+2) % p
assert all(len(b) == 1 or (b[1]**2-4*b[0]) % p for b in blocks)


def unit():
    return [a for b in blocks for a in ([1] if len(b) == 1 else [1, 0])]


def act(v):  # A/gamma = I+N
    return [(v[i]+dot(row, v)) % p for i, row in enumerate(N)]


def product(u, v):
    out, i = [], 0
    for b in blocks:
        if len(b) == 1:
            out += [u[i]*v[i] % p]
        else:
            P, S = b
            a, b0 = u[i:i+2]
            c, d = v[i:i+2]
            out += [(a*c-P*b0*d) % p, (a*d+b0*c+S*b0*d) % p]
        i += len(b)
    return out


def dot(u, v):
    return sum(a*b for a, b in zip(u, v)) % p


def addrow(rows, v):
    for j, row in rows.items():
        v = [(a-v[j]*b) % p for a, b in zip(v, row)]
    j = next((j for j, a in enumerate(v) if a), None)
    if j is None:
        return
    rows[j] = [a*pow(v[j], -1, p) % p for a in v]


x = act(unit())
assert x == [a for b in blocks for a in ([(1+b[0]) % p] if len(b) == 1 else [1, 1])]
powers = [unit()]
for k in range(9):
    powers.append(product(x, powers[-1]))
D = {j: [(j*a-b) % p for a, b in zip(act(powers[j-1]), powers[j])]
     for j in (2, 3, 4)}
tests = ([D[2]] + [product(D[3], powers[i]) for i in range(3)]
         + [product(D[4], powers[i]) for i in range(6)]
         + [product(D[4], D[4])])
rows = {}
for v in tests:
    addrow(rows, v)
assert len(rows) == 11
basis = []
for j in range(n):
    if j not in rows:
        u = [int(i == j) for i in range(n)]
        for k, row in reversed(rows.items()):
            u[k] = -dot(u, row) % p
        assert all(not dot(u, v) for v in tests)
        basis.append(u)
assert len(basis) == 2
print('11 independent C(4) identities on the frozen thirteen; old-weight plane dimension 2')

# Residual moment (coefficient of the target mass m, old weights a,b).
M = [((7*q+2)**i*pow(i+1, -1, p) % p,
      -dot(basis[0], f) % p, -dot(basis[1], f) % p)
     for i, f in enumerate(powers)]
monomials = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
exponents = {key: j for j, key in enumerate(monomials)}
perms = [(pi, (-1)**sum(pi[i] > pi[j] for j in range(4) for i in range(j)))
         for pi in permutations(range(4))]
rows = {}
for I in combinations(range(5), 4):
    for J in combinations(range(6), 4):
        v = [0]*len(monomials)
        for pi, s in perms:
            coeff = {(0, 0, 0): s}
            for i, j in zip(I, pi):
                out = {}
                for e, b in coeff.items():
                    for k, a in enumerate(M[i+J[j]]):
                        t = tuple(x+(k == l) for l, x in enumerate(e))
                        out[t] = (out.get(t, 0)+a*b) % p
                coeff = out
            for e, b in coeff.items():
                k = exponents[e]
                v[k] = (v[k]+b) % p
        addrow(rows, v)
assert len(rows) == len(monomials) == 15
print('4x4 residual-moment minors span all 15 ternary quartics; no <=3-node residual')
