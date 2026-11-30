"""Literal asymmetric alias splitter on the two-copy grade-seven release."""
from head6 import *
from pathlib import Path
import argparse,hashlib,json

def nominal(t,f):
    return C(f**(size(t)-1))
def primitive(t,f):
    return C(f**size(t)/size(t))
def result():
    A,L,B,x,d,_=build()
    assert len(A)==11 and x==Q(1,2)
    G=tree(A,T6,H)
    # Actual family slope and midpoint defect are independent, not two
    # nominal names for the same high correction.
    d1=[eq(L,vs[:8])-eq(B,vs[:8])for vs in G.values()]
    d2=[eq(A[-1],vs[:-1])-primitive(t,x)for t,vs in G.items()]
    assert rnk([d1,d2])==2
    assert all(not a and not b for t,a,b in zip(T6,d1,d2,strict=True)if size(t)<=5)
    ii,jj=next((i,j)for i,v in enumerate(d1)for j,w in enumerate(d1)if v*d2[j]!=w*d2[i])
    print('Actual independent size-six primitive minors:',T6[ii],T6[jj],d1[ii]*d2[jj]-d1[jj]*d2[ii])
    K=s.Matrix(list(G.values())).T.nullspace()
    pol=[s.Poly(sum(v[j]*X**(size(t)-1)for j,t in enumerate(T6)),X)for v in K]
    Q0=s.Poly(X**2*(X-1)**2,X);Q1=s.Poly(X**3*(X-1)**3,X)
    J0=s.Matrix([[f.nth(j)for j in range(6)]for f in pol])
    shape=s.Matrix([[f.diff().nth(j)for j in range(6)]for f in (Q0,Q1)])
    assert J0.rank()==shape.rank()==J0.col_join(shape).rank()==2
    ans=[rankpairs(A,T6)]
    for y in (Q(1,4),Q(7,10)):
        ff=tree(A,T5,H)
        A.append(solve(list(ff.values()),[primitive(t,y)for t in T5],H))
        assert all(tree(A,T6,H)[t][-1]==nominal(t,y)for t in T6)
        ans.append(rankpairs(A,T6))
    assert ans==[(10,12),(11,12),(12,12)]
    y,z=Q(1,4),Q(7,10)
    assert Q0.diff().eval(y)*Q1.diff().eval(z)!=Q0.diff().eval(z)*Q1.diff().eval(y)
    w=Q(4,5);g=tree(A,T6,H)
    A.append(solve(list(g.values()),[primitive(t,w)for t in T6],H))
    assert all(tree(A,T,H)[t][-1]==nominal(t,w)for t in T)
    assert all(A[-1][j]for j in (10,11,12))
    print('Strict two-family physical stages:',len(A),'; actual/augmented V6 ranks at widths 11,12,13:',ans)
    print('True through-six incoming reads at w=4/5; literal x,y,z taps:',*[str(A[-1][j])for j in (10,11,12)])
    return A,L,B,d

def encode(z):
    A,L,B,D=z
    f=lambda a:list(map(str,a))
    return (json.dumps(dict(A=[f(a)for a in A],old_clone_delta=f(D),B=f(B),L=f(L)),sort_keys=True,separators=(',',':'))+'\n').encode()
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--emit',type=Path)
    u=p.parse_args()
    data=encode(result())
    print('Literal SHA-256:',hashlib.sha256(data).hexdigest())
    if u.emit:u.emit.write_bytes(data)
    else:assert Path(__file__).with_name('literal.json').read_bytes()==data
