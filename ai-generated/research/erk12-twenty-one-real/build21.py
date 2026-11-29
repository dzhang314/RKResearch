"""Exact scalar, reverse and literal tableau certification in the oriented real field."""
from fractions import Fraction
from itertools import product
import gzip,hashlib,json,argparse
from functools import reduce
from pathlib import Path
import identity8 as exact
from specialize8 import Poly,FQ,Field,reduce_mesh,specialize
from real_embedding import orient,spec_interval
P,Tq,Sq=reduce_mesh(exact.h)
field=Field(P,Sq)
K=field.make
H,SI,TI=orient(P,Tq,Sq)
V,S,T=K(Poly([0,1])),K((Poly(),Poly([1]))),K(Tq)
Z,O=K(),K(1)
def vec0(n):return [Z]*n
def pad(x,n):return x+vec0(n-len(x))
def e(j,n):return [K(i==j)for i in range(n)]
def add(a,b,z=O):return [x+z*y for x,y in zip(a,b,strict=True)]
def mul(p,q):
    v=vec0(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if b:v[i+j]=v[i+j]+a*b
    return v
def nd(a):return reduce(mul,([-t,O]for t in a),[O])
def ev(p,y):
    a=Z
    for t in reversed(p):a=t+y*a
    return a
def I(p):return [Z]+[t/(i+1)for i,t in enumerate(p)]
def ell(p):return sum((t/(i+1)for i,t in enumerate(p)),Z)
def dt(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def s(a,q):return [q*t for t in a]
def solve(M,b):
    b=[[a] if hasattr(a,'field') else list(a) for a in b]
    n=len(M)
    mat=[list(m)+x for m,x in zip(M,b,strict=True)]
    for j in range(n):
        i=next(i for i in range(j,n)if mat[i][j])
        mat[j],mat[i]=mat[i],mat[j]
        mat[j]=s(mat[j],1/mat[j][j])
        for i in range(n):
            if i!=j and mat[i][j]:mat[i]=add(mat[i],mat[j],-mat[i][j])
    return [row[n:]for row in mat]
def sol(M,b):return [u[0] for u in solve(M,b)]
def powrow(c,n):return [c**i for i in range(n)]
def coords(z):return [sum(row,Z)for row in z]
def cardinal(xs):
    a=[]
    for i,x in enumerate(xs):
        p=nd(y for j,y in enumerate(xs)if i!=j);a.append(ell(p)/ev(p,x))
    return a
def Efun(D,y):return [ev(v,y)for v in zip(*D)]
def Ifun(D,y):return [ev(I(v),y)for v in zip(*D)]
def q(t):
    t=Fraction(t);return K(FQ(t.numerator,t.denominator))
def fchart():
    A=[list(map(q,r))for r in [[],['1/3'],[0,'2/3'],['1/12','1/3','-1/12'],['7/4',-9,'9/4',6],
        ['-3/64','9/8','-9/64','-27/64','-1/64'],['-65/4',81,'9/4',-33,-1,-32]]]
    b=list(map(q,['11/120',0,'27/40','27/40','1/12','-8/15','1/120']))
    c=coords(A)
    mu=b+[Z];m1=[x*y for x,y in zip(b,c)]+[Z]
    A.append(b)
    def d4(n):return [powrow(Z,n),powrow(O,n),[O/(i+1)for i in range(n)],[O/(i+2)for i in range(n)]]
    D4=solve(d4(4),[e(0,8),e(7,8),mu,m1])
    A.append(Ifun(D4,O/2))
    D5=solve(d4(5)+[powrow(O/2,5)],[e(0,9),e(7,9),pad(mu,9),pad(m1,9),e(8,9)])
    return A,D5,mu,D4

def reverse(ar,br,rr):
    x=br*(br-ar)/(2*ar*(1-2*ar)); c=[Z,ar,br,O,O]; b=cardinal(c[:4])
    z=1/(24*b[3]*x*ar);y=(O/(6*b[3])-b[2]*x*ar/b[3]-z*br)/ar
    R=[[],[ar],[br-x,x],[1-y-z,y,z],b]
    d=[dt(row,c)-yy**2/2 for row,yy in zip(R,c)]
    e3=[dt(row,[yy*yy for yy in c])-yy**3/3 for row,yy in zip(R,c)]
    ad=[dt(row,d)for row in R]
    U=[[d[i],c[i]*d[i]]for i in (1,2)]
    eu=sol(U,[e3[i]for i in (1,2)])
    au=sol(U,[ad[i]for i in (1,2)])
    assert all(e==di*ev(eu,ci) and a==di*ev(au,ci)
               for di,ci,e,a in zip(d,c,e3,ad))
    er,hr=ev(eu,rr),ev(au,rr)
    sig1=nd([Z,Z,O,O]); sig2=nd([Z,O,O/2,rr])
    lin=[[O]*5,[yy**2-er*yy for yy in c],[v-hr*yy for v,yy in zip(d,c)]]
    rhs=[rr,rr**3/3-er*rr**2/2,-hr*rr**2/2]
    W=[('',[O]*5,[O],None)]
    tail={'':None}
    for _ in range(4):
        W=[q for k,v,p,_ in W for q in [('A'+k,[dt(row,v)for row in R],I(p),v),
                                        ('C'+k,[a*b for a,b in zip(c,v)],[Z]+p,v)]]
        for k,v,p,pr in W:
            tail[k]=pr if k[0]=='A' else s(tail[k[1:]],rr) if tail[k[1:]] is not None else None
    for k,v,p,_ in W:
        nom=pad(p,5)[4]
        a=24*(nom/5-dt(b,v))+nom/5
        pp=add(add(pad(p,5),sig1,-a),sig2,a-nom)
        N=sol(U,[v[i]-ev(pp,c[i])for i in (1,2)])
        assert all(v[i]-ev(pp,c[i])==d[i]*ev(N,c[i])for i in range(5))
        nv=ev(N,rr)
        form=tail[k] if tail[k] is not None else [rr**3]*5
        lin.append(add(form,c,-nv)); rhs.append(ev(pp,rr)-nv*rr**2/2)
    ids=(0,1,2,15,16)
    last=sol([lin[i]for i in ids],[rhs[i]for i in ids])
    assert all(dt(u,last)==v for u,v in zip(lin,rhs))
    R.append(last);c.append(rr);d.append(dt(last,c)-rr**2/2)
    M=[powrow(ci,4)+[di,ci*di]for di,ci in zip(d,c)]
    DR=solve(M,[e(i,6)for i in range(6)])[:4]
    # The true original words check every part used by the endpoint argument.
    st=[([O]*6,[O])]
    decode=lambda w:[dt(row,w)for row in DR]
    for k in range(4):
        assert all(not any(add(pad(p,4),decode(w),-O)) for w,p in st)
        st=[e for d0,p in st for e in [([dt(row,d0)for row in R],I(p)),
                                       ([t*u for t,u in zip(c,d0)],[Z]+p)]]
    for v,w in st:
        rho=add(w,pad(decode(v),5),-O)
        a=24*ell(rho)+w[4]/5
        assert rho==add(s(sig1,a),sig2,w[4]-a)
        Xw=add(mul([O,-O],w),pad(decode([(1-t)*u for t,u in zip(c,v)]),6),-O)
        Aw=add(I(w),pad(decode([dt(row,v)for row in R]),6),-O)
        assert not ev(Xw,Z) and not ev(Xw,O) and not ev(Aw,Z) and ev(Aw,O)==ell(rho)
    assert coords(R)==c
    return R,DR

def gamma(x,w,rr):
    ys=[1-t for t in x]
    X=[-O,2*O]; E=nd([Z,O]);h=mul(E,X)
    Hs=[h,mul(h,mul(X,X)),mul(h,X),mul(h,mul(X,mul(X,X)))]
    Bs=[E,mul(E,X),mul(E,mul(X,X)),mul(E,mul(X,mul(X,X)))]
    Vset=[nd([Z,Z,O,O]),nd([Z,O,O/2,rr])]
    v0=Bs+Vset
    pairs=[(i,j)for i in range(6)for j in range(i)]
    Pval=[[ev(f,t)for t in ys]for f in v0]; Pint=[[ev(I(f),t)for t in ys]for f in v0]
    am=[[ev(f,t)*u for t,u in zip(x,w)]for f in Hs]
    rw=[(j,k)for j in (0,1)for k in range(4)]+[(j,k)for j in (2,3)for k in (4,5)]
    L=[[am[j][i]*Pval[k][r]for i,r in pairs]for j,k in rw]
    rhs=[dt(am[j],Pint[k])for j,k in rw]
    ss=lambda h:specialize(h,field,Tq)
    assert not ss(exact.h)
    g=-ss(exact.b[0])/ss(exact.b[1])
    k=-ss(exact.L)/ss(exact.K1)
    for ix,val in zip((0,6,14),(k,Z,g)):
        L.append(e(ix,15));rhs.append(val)
    sol0=sol(L,rhs)
    G=[vec0(6)for _ in range(6)]
    for (i,j),vv in zip(pairs,sol0):G[i][j]=vv
    assert all(dt(v,sol0)==u for v,u in zip(L,rhs))
    for j in range(2):
        C=[dt(am[j],[row[k]for row in G])for k in range(6)]
        epsilon=dt(C,ys)-dt(am[j],[y*y/2 for y in ys])
        J=[w0*(ev(I(Hs[j]),O/2)*ev([Z,4*O,-4*O],xx)-ev(I(Hs[j]),xx))for xx,w0 in zip(x,w)]
        for k in (4,5):
            delta=[dt(row,Pval[k])-z for row,z in zip(G,Pint[k])]
            assert not (epsilon*ell(v0[k])+dt(add(C,J),delta)),('exact unary residual',j,k)
    print('all 12 linear and four coupled unary gates checked independently in the special field',flush=True)
    return G

def merge(A,b):
    out=[];w=[];who=[];aliases=[]
    for i,row in enumerate(A):
        v=vec0(len(out))
        for j,a in enumerate(row):
            if a:v[who[j]]=v[who[j]]+a
        k=next((j for j,a in enumerate(out)if pad(a,len(out))==v),None)
        if k is None:
            k=len(out);out.append(v);w.append(b[i])
        else: aliases.append((i,who.index(k))); w[k]=w[k]+b[i]
        who.append(k)
    return out,w,aliases

def special(trace=None):
    # Ascending mesh; primal interior coordinates in reverse chronology:
    # -v,+t,+s,-s,-t,+v in centered coordinates.
    xx=[Z,(1-T)/2,(1-V)/2,(1-S)/2,(1+S)/2,(1+V)/2,(1+T)/2,O]
    ww=cardinal(xx)
    assert all(ww) and all(dt(ww,[v**j for v in xx])==1/K(j+1)for j in range(12))
    o=[2,6,4,3,1,5]
    x=[xx[i]for i in o];w=[ww[i]for i in o]
    R,DR=reverse(1-xx[1],1-xx[3],1-xx[2])
    print('all literal reverse words and lower and upper polynomial relations passed',flush=True)
    G=gamma(x,w,1-xx[2])
    F,DF,_,_=fchart()
    A=R+[pad(row,6+i)for i,row in enumerate(R)]
    cR=coords(R)
    ys=[1-z for z in x]+[Z,O]
    vr=[O]*6+[-O]*6+w+[ww[-1],ww[0]]
    for j,y in enumerate(ys):
        row=pad(Ifun(DR,y),12+j)
        if j<6:
            for i,yi in enumerate(ys[:j]):
                coef=G[j][i]
                if not coef:continue
                c0=pad(s(Efun(DR,yi),-O),12+j);c0[12+i]=O
                for k,rr in enumerate(cR):
                    if rr==yi:c0[k]=c0[k]+1/w[i];c0[k+6]=c0[k+6]-1/w[i]
                row=add(row,c0,coef)
        A.append(row)
    assert coords(A)==cR+cR+ys
    for j,r in enumerate(cR):
        i=ys.index(r)
        for a in A:assert pad(a,20)[j+6]/vr[j+6]==pad(a,20)[12+i]/vr[12+i]
    p=F[:];wp=vec0(len(F));pc=[]
    for j in range(19,-1,-1):
        y=1-sum(A[j],Z);l=[vr[i]*A[i][j]/vr[j]for i in range(19,j,-1)]
        row=Ifun(DF,y)
        for a,k in zip(l,pc):
            if a:row=add(row,Efun(DF,k),-a)
        p.append(row+l);wp.append(vr[j]);pc.append(y)
    B,Vp,aliases=merge(p,wp)
    if trace is not None:trace.update(rawA=p,rawb=wp,reverse=A,reverse_b=vr,forward_decoder=DF)
    assert len(B)==21 and len(aliases)==8
    c=coords(B)
    assert all(dt(Vp,[a**j for a in c])==1/K(j+1)for j in range(12))
    bush=13*dt(Vp,[t**12 for t in c])-1
    bi=spec_interval(bush,H,SI)
    assert bi.lo>Fraction(7873,10**10) and bi.hi<Fraction(7874,10**10)
    print('exact folding 29→21',aliases,'positive next bush',bi,flush=True)
    return B,Vp,c,aliases,bush

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--emit',type=Path)
    ap.add_argument('--trace',type=Path)
    args=ap.parse_args()
    trace={} if args.trace else None
    A,b,c,aliases,bush=special(trace)
    if args.emit:
        p=lambda q:[str(z)for z in q.coeffs()]
        v=lambda q:q.code()
        data={'vpoly':p(P),'t':p(Tq),'s2':p(Sq),'A':[[v(a)for a in row]for row in A],
              'b':[v(t)for t in b],'c':[v(t)for t in c],'aliases':aliases,'bush':v(bush)}
        s=(json.dumps(data,separators=(',',':'))+'\n').encode()
        out=gzip.compress(s,compresslevel=9,mtime=0)
        args.emit.write_bytes(out)
        print('literal sha256',hashlib.sha256(out).hexdigest(),'bytes',len(out),flush=True)
    if args.trace:
        def encode(v):return [encode(z)for z in v]if isinstance(v,(list,tuple))else v.code()
        data={k:encode(z)for k,z in trace.items()}
        args.trace.write_bytes(gzip.compress((json.dumps(data,separators=(',',':'))+'\n').encode(),compresslevel=9,mtime=0))
if __name__=='__main__':main()
