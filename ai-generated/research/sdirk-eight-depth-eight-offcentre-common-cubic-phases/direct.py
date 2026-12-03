"""Section-based comparator: reconstruct original g-resultants by integer interpolation."""
import json
from functools import reduce
from itertools import combinations
from math import factorial
from pathlib import Path
from flint import fmpz_poly as Z,fmpz_mat

R=Path(__file__).resolve().parent
arch=json.loads((R/'phases.json').read_text())
orig=json.loads((R.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
def raw(m):return {tuple(j):v for j,v in m}
def at(tab,g):
    nx=max(j for i,j in tab)
    return [sum(a*g**i for (i,r),a in tab.items()if r==j)for j in range(nx+1)]
def val(t,g,x):return sum(v*g**i*x**j for (i,j),v in t.items())
def grid(p,c):return {(i,j):v for (i,j,k),v in raw(p).items()if k==c}
def primitive(f):return f//int(f.content() if f.leading_coefficient()>0 else -f.content())
def gcd(a):return primitive(reduce(lambda u,v:u.gcd(v),a))
def deg(tab):return max(i for i,j in tab),max(j for i,j in tab)
def syl(f,h):
    a,b=len(f)-1,len(h)-1
    return int(fmpz_mat([[0]*i+f[::-1]+[0]*(b-i-1)for i in range(b)]+[[0]*j+h[::-1]+[0]*(a-j-1)for j in range(a)]).det())
def full(f,h):
    a,m=deg(f);b,n=deg(h);bound=a*n+b*m
    values=[syl(at(f,k),at(h,k))for k in range(bound+1)]
    # Delta^i f(0)/i! is integral for a polynomial with integer coefficients.
    base=Z(1);X=Z([0,1]);out=Z(0)
    for i in range(bound+1):
        if not any(values):break
        z,rem=divmod(values[0],factorial(i));assert rem==0
        out+=base*z;base*=X-i
        values=[b-a for a,b in zip(values,values[1:])]
    return primitive(out)

def main():
    H,chi=map(raw,[arch['H'],arch['chi']]);q=list(map(raw,arch['cofactors']));p=list(map(raw,arch['hankel']))
    pg=[grid(w,0)for w,c,n in orig['projections']]
    co=[[grid(w,i)for i in range(4)]for w,c,n in orig['forms']]
    # Verify actual removed powers and contents by computing the full cofactor identity at a grid.
    # A single constant normalization is fixed separately for each of the seven identities.
    from fractions import Fraction as F
    scales=[None]*7
    for g in range(26):
        for x in range(16):
            vals=[[val(d,g,x)for d in row]for row in co]
            ks=[(-1)**i*int(fmpz_mat([row[:i]+row[i+1:]for row in vals]).det())for i in range(4)]
            h=[val(d,g,x)for d in q];b=g*g*(3*x-2)*val(H,g,x)*val(chi,g,x)
            before=ks+[h[i]*h[j]-h[k]*h[l]for i,j,k,l in ((0,2,1,1),(0,3,1,2),(1,3,2,2))]
            after=[b*z for z in h]+[g*val(z,g,x)for z in p]
            for i,(lhs,rhs)in enumerate(zip(before,after)):
                if rhs:
                    if scales[i] is None:scales[i]=F(lhs,rhs)
                    assert scales[i]!=0 and lhs==scales[i]*rhs
                else:assert lhs==0
    assert all(t is not None for t in scales) and len(set(scales[:4]))==1
    G={int(d):Z(v)for d,v in arch['covers'].items()};X=Z([0,1])
    assert gcd([full(q[0],z)for z in q[1:]])==X**22
    assert gcd([full(a,b)for a,b in combinations(p,2)])==X**76*G[54]**2*G[72]
    assert gcd([full(d,H)for d in pg])==X**24*G[72]
    assert gcd([full(d,chi)for d in pg])==X**18*G[150]
    lines=[]
    for d in pg:
        a,b=deg(d)
        lines.append(Z([sum(z*2**j*3**(b-j)for (r,j),z in d.items()if r==i)for i in range(a+1)]))
    assert gcd(lines)==G[42]
    print('Original 3x4 cofactors and three residual Hankel identities confirmed with fixed nonzero rational prefactors at 416 full integer sections.')
    print('Ten original x-resultants independently reconstructed from padded integer Sylvester determinants via exact falling-factorial interpolation.')
    print('The four complete original diagonal gcds and the retained 3x=2 section agree coefficient by coefficient; no modular zero used.')


if __name__=='__main__':
    main()
