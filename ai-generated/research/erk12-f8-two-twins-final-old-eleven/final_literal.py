"""Original actual local rows, never pooled until after a complete word."""
from final_head_arb import G as G0,y0,a,da
from final_verify import u,r,p,s,t,yy,gam,tail,Y,g,bb as lam,Z as z,O as o,ck as eq,aQ
from flint import arb,arb_mat
from itertools import combinations,product
from math import prod
from fractions import Fraction


def AB(v):
    if isinstance(v,arb):
        return v
    return aQ(Fraction(v))

def ev(P,x):
    a=z
    for v in P[::-1]:
        a=a*x+v
    return a
def ip(P):
    return [z]+[v/(i+1)for i,v in enumerate(P)]
def out(a):
    return a.str(14,radius=False)
def dot(v,w):
    return sum((a*b for a,b in zip(v,w)),z)

G=[list(map(AB,v)) for v in G0]
cl=list(map(AB,y0))
pool0=lambda v:[(v[2]+v[4])/2,(v[3]+v[5])/2]
def features():
    v=[o]*len(G)
    d=[dot(row,cl)-x*x/2 for x,row in zip(cl,G)]
    gy=[x*d0 for x,d0 in zip(cl,d)]
    powers=[[x**k for x in cl]for k in range(1,5)]
    gl=[dot(row,powers[2])-x**4/4 for row,x in zip(G,cl)]
    hh=[dot(row,gy)for row in G]
    return [v,*powers,d,gy,gl,hh]
sp=[(1,o),(2,o/2),(3,o/3),(4,o/4),(5,o/5),(3,z),(4,z),(5,z),(5,z)]
piv=[]
for j,(y0,y1) in enumerate(zip([u,t,r,*[x/p for x in tail]],gam[2:]+[x/g[0]for x in g[5:8]])):
    M=features()
    fs=(0,1,2,3,5,6) if j==0 else tuple(range(9))
    former=[o,s] if j==0 else [o,s,u]
    ratios=[o,gam[1]] if j==0 else gam[:3]
    n=len(G) if j in (1,2) else 6 if j==0 else 9
    targets=[]
    for i in fs:
        k,c=sp[i]
        H=[dot(row,M[i])for row in G]
        v=pool0(H) + ([H[6]] if j else [])
        if k<=3:
            v0=z
        else:
            l=k-2
            v0=sum((cmpg*(v0-c*cmpy**k)*prod((y0-q)/(cmpy-q)for k0,q in enumerate(former[:l])if k0!=j0)
                 for j0,(cmpg,cmpy,v0) in enumerate(zip(ratios[:l],former[:l],v[:l]))),z)
        targets.append(c*y0**k+v0/y1)
    for kx in combinations(range(len(fs)),n):
        A=arb_mat([[M[fs[k]][i]for i in range(n)]for k in kx])
        det=A.det()
        if 0 not in det:
            break
    else:
        raise AssertionError("actual primitive matrix rank")
    sol=A.solve(arb_mat([[targets[k]]for k in kx]))
    tap=[sol[i,0]for i in range(n)]+[z]*(len(G)-n)
    piv.append((n,out(det)))
    for i,v in zip(fs,targets):
        eq(dot(tap,M[i]),v)
    if j==1:
        assert 0 not in tap[6]
        print('actual t reads u:',out(tap[6]))
    G.append(tap)
    cl.append(y0)

G.extend([[o/p]+[z]*(len(G)-1),[z]*(len(G)+1)])
cl.extend([o/p,z])
assert len(G)==len(cl)==14 and list(map(len,G))==list(range(14))
pool=lambda v:[*pool0(v),*v[6:12]]
Wrd={"":([o]*14,o)}
p5={}
for k in range(1,7):
    for letters in product("LY",repeat=k):
        name=''.join(letters)
        v,cf=Wrd[name[1:]]
        if name[0]=='L':
            v,cf=[dot(row,v)for row in G],cf/k
        else:
            v=[c*w for c,w in zip(cl,v)]
        Wrd[name]=v,cf
        errors=[a-cf*(yy/p)**k for a,yy in zip(pool(v),Y[:8])]
        if k<=3:
            for value in errors:
                eq(value,z)
        if k in (4,5):
            l=k-2
            xx=[yy/p for yy in Y[:l]]
            for i,f in enumerate(errors):
                z0=Y[i]/p
                q=sum((g[j]*errors[j]*prod((z0-t)/(xx[j]-t)for k,t in enumerate(xx)if j!=k)for j in range(l)),z)
                eq(g[i]*f,q)
            if k==5:
                p5[name]=[x*h for x,h in zip(g[:3],errors[:3])]
# Physical old a is matched to actual L, but the degree-four indicator is paid.
raw_d=[v-y*y/2 for v,y in zip(Wrd["LY"][0],cl)]
Da=[(y-1)*(y-s)*d/((a-1)*(a-s)*da)for y,d in zip(cl,raw_d)]
for i,q in enumerate(Da[:12]):
    eq(q,o if i==1 else z)
q=[aQ(2,3)]
b=q[0];af=(24-45*b+20*b*b)/(30*(1-b)**2)
K=lambda x:x*(x-1)
H=lambda x:K(x)*(x-af)*(x-b)
actual=dot([lam[i]*H(o-x)for i,x in enumerate(Y[:8])],pool([dot(row,Da)for row in G]))
eq(actual,z)
print("actual final old indicator is projected silent by the true degree-five profile")
trip=next(t for t in combinations(p5,3)if 0 not in arb_mat([p5[i]for i in t]).det())
print("strict original affine/quad feature pivots",piv)
print("all 62 actual original L/Y words through fifth; true scalar fifth rank 3 from",*trip)
