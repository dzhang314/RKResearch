from exactmodels import *
from flint import nmod_mpoly_ctx
from itertools import combinations
MC=nmod_mpoly_ctx.get(('T','M'),479)
def sm(f):
    out={}
    for (i,j,k),a in f.terms():
        out[i,j]=(out.get((i,j),0)+int(a.numer())*pow(int(a.denom())%479,-1,479)*pow(44,k,479))%479
    return MC.from_dict(out)
def gd(f):
    for i,g in enumerate(G):
        while f and (v:=trydiv(f,g)) is not None:f=v
    return f
def d4(mm):
    out=[[q.num(reduce(lambda x,y:x|y,(c.d for c in row),Counter())) for q in row] for row in mm]
    def det(m):
        if len(m)==1:return m[0][0]
        ret=ZERO
        for i,v in enumerate(m[0]):
            if not v:continue
            dx=det([r[:i]+r[i+1:] for r in m[1:]])
            if dx:
                row=rem(v*dx)
                ret=ret-row if i%2 else ret+row
        return ret
    f=gd(det(out))
    assert f
    return f

def c_first(perm,pen,order):
    """C is physical 13: one U cubic before either raw."""
    clear()
    rows=prog(perm,pen,order)
    rows={k:a+[r] for k,a,r in rows}
    assert not any(rows['6C'][:3])
    p=sat(rows['6C'][3].n); assert tuple(p.degrees())[:2]==(0,3)
    data=[]
    for keys in [('6B','7B','2C','2B'),(('6B','2C','2B','k_') if (pen=='H')==(order=='CIR') else ('7B','2C','2B','k_'))]:
        f=d4([rows[k] for k in keys]);g=sm(f)
        assert tuple(f.degrees())[:2]==tuple(g.degrees())
        data.append(g)
    pp=sm(p)
    assert tuple(pp.degrees())==(0,3)
    r=data[0].resultant(data[1],'T')
    assert pp.gcd(r).total_degree()==0
    a,q,c,f,d1=[roots[j] for j in perm];t,u,v,d=[1-i for i in (q,c,f,d1)]
    nd=[K(0),*roots,K(1)]
    def card(i,nd):
        p=monic(j for j in nd if j!=i); return [p1/ev(p,i) for p1 in p]
    beta=lambda x:J(card(x,nd),K(1))
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    Gf=lambda i:J(F,i)
    kt=lambda i:(J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a)
    HB=-(M*sp(t-u)+sp(kt(d1)*(d-u)))*sp(1/(kt(f)*(v-u)))
    r0=beta(f)*v/(beta(d1)*d)
    n0=sp(r0*v)-HB*sp(d)
    assert pp.gcd(sm(rem(n0))).total_degree()==0
    # Compute the U-cubic also without dividing by the suffix determinant.
    hu=-(M*sp(t-v)+sp(kt(d1)*(d-v)))*sp(1/(kt(c)*(u-v)))
    hv=rem(HB);hu=rem(hu)
    fc={j:J(card(j,nd),c)-Gf(c)*J(card(j,nd),a)/Gf(a) for j in (c,f,d1,q)}
    clear()
    g=Q(sp(fc[q]*kt(q)))/Q(M)
    for j,xv,cv in [(c,u,hu),(f,v,hv),(d1,d,ONE)]:
        g-=Q(sp(fc[j]*ev(card(xv,[u,v,d]),t)))/Q(cv)
    g=sat(g.n)
    assert not rem(g*sp(1/lead(g)[1])-p*sp(1/lead(p)[1]))
    print('PASS',''.join(map(str,perm)),pen,order,'U cubic, minors',tuple(data[0].degrees()),tuple(data[1].degrees()),'regular/singular coprime',flush=True)

def rci(perm,pen):
    clear();rows={k:a+[r] for k,a,r in prog(perm,pen,'RCI')}
    gates=[]
    for k in ('k_','2C','2B'):
        f=d4([rows[i] for i in ('6C','6B','7B',k)]);ff=sm(f)
        assert tuple(f.degrees())[:2]==tuple(ff.degrees())
        gates.append(ff)
    pp,f,g=gates
    assert tuple(pp.degrees())==(0,3)
    assert pp.gcd(f.resultant(g,'T')).total_degree()==0
    print('PASS',''.join(map(str,perm)),pen,'RCI',*[tuple(f.degrees()) for f in gates],flush=True)

def coefs_z(p):
    ds=[{} for _ in range(p.degrees()[0]+1)]
    for (i,j,k),c in p.terms():ds[i][0,j,k]=c
    return [ctx.from_dict(f) for f in ds]

def res(a,b):
    assert a and b
    aa=coefs_z(a);bb=coefs_z(b)
    m,n=len(aa)-1,len(bb)-1
    M=[[ZERO]*(m+n) for _ in range(m+n)]
    for k in range(n):M[k][k:k+m+1]=aa
    for k in range(m):M[n+k][k:k+n+1]=bb
    @lru_cache(maxsize=None)
    def det(mask):
        k=mask.bit_count()
        if k==m+n:return ONE
        out=ZERO
        for j,c in enumerate(M[k]):
            if not c or mask>>j&1:continue
            v=rem(c*det(mask|1<<j))
            out=out-v if (mask>>(j+1)).bit_count()%2 else out+v
        return out
    return rem(det(0))


def icr(perm,pen):
    clear();rows={k:c+[r] for k,c,r in prog(perm,pen,'ICR')}
    fs=[]
    for ks in [('6C','6B','7B','2B'),('6C','6B','7B','3_'),('6C','7B','2C','2B')]:
        f=d4([rows[i] for i in ks]);fs.append(f)
    outs=[]
    for g in fs[1:]:
        rr=res(fs[0],g)
        h=sat(rr); m=sm(h)
        assert h and tuple(h.degrees())[:2]==tuple(m.degrees());outs.append(m)
    assert outs[0].gcd(outs[1]).total_degree()==0
    print('PASS',''.join(map(str,perm)),pen,'ICR',*[f.degrees()[1] for f in outs], 'gcd 1',flush=True)


if __name__=='__main__':
    from singular import run as singular
    mode=sys.argv[1]
    for pi in orbits()[int(sys.argv[2]) if len(sys.argv)>2 else 0:int(sys.argv[3]) if len(sys.argv)>3 else 15]:
        for pen in 'HD':
            if mode=='singular':singular(pi,pen)
            elif mode=='c-first':
                for order in ('CIR','CRI'):c_first(pi,pen,order)
            elif mode=='rci':rci(pi,pen)
            elif mode=='icr':icr(pi,pen)
            else:raise ValueError(mode)
