"""Rebuild the four complete original Q[g,Y] certificates, recording all base Bézout identities."""
from pathlib import Path
from math import factorial
import json,lzma,sys
from flint import fmpz_poly as Z,fmpq_poly as N,fmpq as QQ
from rational import algebras,solve,record

R=Path(__file__).resolve().parent
rank=json.loads((R.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
def diagonals(u):
    tab,c,e=rank['projections'][1]
    s=Z([sum(z*u**j for (a,j,k),z in tab if a==i)for i in range(43)])
    fs=s.factor()[1];q=next(f for f,n in fs if f.degree()==3);z=next(f for f,n in fs if f.degree()==12)
    assert len(fs)==3 and s*(q.leading_coefficient()**2*z.leading_coefficient())==s.leading_coefficient()*Z([0,1])**(12 if u==1 else 24)*q**2*z
    print('lost ratio',u,'single original S(g,u) degree',s.degree(),'origin order',12 if u==1 else 24,'other factors 3^2 and 12^1')
    return [list(map(int,q)),list(map(int,z))]

def run(u,G):
    base=[]; A,ext=algebras(G,base);g=A(N([0,1]));iv=lambda q:QQ(1,int(q))
    def section(tab):
        vals=[]
        for k in range(4):
            raw={i:sum(z*u**j for(a,j,b),z in tab if a==i and b==k)for (i,j,b),_ in tab if b==k}
            vals.append(A(N([raw.get(i,0)for i in range(1+max(raw))])))
        return vals
    m,l=[section(rank['forms'][j][0])for j in (0,2)]
    m[-1].inv();l[-1].inv()
    q=[m[3]*l[k]-l[3]*m[k]for k in range(3)];q=[a/q[2]for a in q]
    if len(G)==4:h=q
    else:
        # Every common point of the original M,L also kills this literal linear remainder.
        a=[m[k]-(m[3]*q[k-1]if k else A(0)) for k in range(3)]
        r=[a[k]-a[2]*q[k]for k in range(2)];h=[r[0]/r[1],A(1)]
    T=ext(h);g=T(g);y=T(A(0),A(1));one=T(1);zero=T(0)
    def evalY(f):
        v=zero
        for a in reversed(f):v=v*y+T(a)
        return v
    assert not evalY(m) and not evalY(l)
    def hop(f):
        z=[zero]*(len(f)+1)
        for i,t in enumerate(f):z[i]-=g*t;z[i+1]+=t*iv(i+1)
        return z
    def ph(f,n):
        for _ in range(n):f=hop(f)
        return f
    def bil(a,b):
        return sum((s*t*(factorial(i)*factorial(j)*iv(factorial(i+j+1)))for i,s in enumerate(a)for j,t in enumerate(b)),zero)
    def head(v):return [2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),(v-1)**2*(v-2)]
    f=head(T(u));rev=head(y);D=bil(ph(f,2),rev);D.inv()
    c=[g*(2 if u==1 else 1),bil(hop([zero]+hop(f)),rev)/D,bil([zero]+ph(f,2),rev)/D,1-g*(1+2*y),1-g*(1+y),1-g]
    for i,s in enumerate(c):
        for t in c[:i]:(s-t).inv()
    rows=[]
    for j in range(6):
        rhs=[bil(ph([zero]*k+f,5-j),[one])for k in range(j+1)]
        rows.append(solve([[e**k for e in c[:j+1]]for k in range(j+1)],rhs))
        rows[-1][-1].inv()
    w=rows[-1]
    for t in w:t.inv()
    Nf=[[]]
    for j in range(1,6):
        Nf.append([(rows[j-1][k]-sum((rows[j][i]*Nf[i][k]for i in range(k+1,j)),zero))/rows[j][j]for k in range(j)])
    nr=[[w[5-j]*Nf[5-j][5-i]/w[5-i]for j in range(i)]for i in range(6)]
    cr=[1-k for k in reversed(c)]
    assert all(sum(q,zero)+g==a for q,a in zip(nr,cr))
    def strict(v):return [sum((a*b for a,b in zip(row,v)),zero)for row in nr]
    def a(v):return [q+g*r for q,r in zip(strict(v),v)]
    def clock(v):return [q*r for q,r in zip(cr,v)]
    def defect(v):return [s-t-w for s,t,w in zip(clock(a(v)),a(clock(v)),a(a(v)))]
    ones=[one]*6;ds=[z-t*iv(2)for z,t in zip(a(cr),clock(cr))]
    cols=[defect(z)for z in (ones,cr,clock(cr),strict(strict(ones)))]
    vals=solve([[v[i]for v in cols]for i in range(4)],[t*t for t in ds[:4]])
    sq=[ds[i]**2-sum((q*v[i]for q,v in zip(vals,cols)),zero)for i in (4,5)]
    for s in sq:s.inv()
    pol=[one]
    for t in c:pol=[v-t*w for v,w in zip([zero]+pol,pol+[zero])]
    nd=[sum((v*iv(k+i+1)for i,v in enumerate(pol)),zero)for k in (0,1)]
    for s in nd:s.inv()
    def rec(z):return [record(z.a.v),record(z.b.v)]
    def vec(v):return [rec(t)for t in v]
    def mat(v):return [vec(r)for r in v]
    def units(v):return [[rec(t),rec(t.inv())]for t in v]
    guards=[D]+[s-t for i,s in enumerate(c) for t in c[:i]]+[r[-1]for r in rows]+w+sq+nd
    # Additional integrality-free witnesses for the first four defect-column pivot.
    from itertools import permutations
    det=zero
    for a0 in permutations(range(4)):
        t=one
        for i,j in enumerate(a0):t*=cols[j][i]
        det+=(-1)**sum(a0[i]>a0[j] for i in range(4)for j in range(i+1,4))*t
    guards.append(det)
    out=dict(u=u,G=G,h=[record(t.v)for t in h],slices=[[record(t.v)for t in a0]for a0 in (m,l)],
             clocks=vec(c),rows=mat(rows),delta=mat(Nf),reciprocal=mat(nr),fit=vec(vals),units=units(guards),bezout=base)
    print('u',u,'deg f',len(G)-1,'deg opposite',len(h)-1,'full rank',(len(G)-1)*(len(h)-1),
          ': both original cubics zero; 33 explicit units;',len(base),'original polynomial Bezout identities.')
    return out

def main():
    cases=[run(u,f)for u in (1,2)for f in diagonals(u)]
    raw=(json.dumps(cases,separators=(',',':'))+'\n').encode()
    path=R/'witness.json.xz'
    if sys.argv[1:]==['--emit']:path.write_bytes(lzma.compress(raw,preset=6))
    else:assert not sys.argv[1:]
    assert lzma.decompress(path.read_bytes())==raw
    print('Original characteristic-zero witnesses matched exactly for the whole four algebras; no residue choices.')
if __name__=='__main__':main()
