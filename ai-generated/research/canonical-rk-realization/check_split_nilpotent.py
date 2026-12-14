"""Split nilpotent exact-flow profiles over Q and paid residue rings."""
from math import prod, factorial, gcd
from fractions import Fraction as F
from check_positive_diagonal_prefix import tree_types
def test(p,m,strong, factors=None):
    def V(x): return x%m if m else F(x)
    def inv(x): return pow(x,-1,m) if m else 1/x
    def dot(x,y):return V(sum(a*b for a,b in zip(x,y)))
    def solve(H,b):
        n=len(b); H=[row[:]+[b[i]] for i,row in enumerate(H)]
        for i in range(n):
            j=next(j for j in range(i,n) if (gcd(H[j][i],m)==1 if m else H[j][i]))
            H[i],H[j]=H[j],H[i]
            s=inv(H[i][i])
            H[i]=[V(s*x) for x in H[i]]
            for j in range(n):
                if i!=j:
                    H[j]=[V(x-H[j][i]*y) for x,y in zip(H[j],H[i])]
        return [r[-1] for r in H]
    nodes=list(range(p))
    if strong and factors:
        nod=[]; wgt=[]
        for q in factors:
            nn=list(range(p))
            bb=solve([[V(x**j) for x in nn] for j in range(p)],
                     [inv(V(j+1)) for j in range(p)])
            j=next(j for j in range(1,p) if gcd(bb[j],q)==1)
            nn.append(nn.pop(j)); bb.append(bb.pop(j))
            nod.append(nn)
        nodes=[V(sum(x*(m//q)*pow(m//q,-1,q) for x,q in zip(col,factors))) for col in zip(*nod)]
    moms=[inv(V(j+1)) for j in range(p)]
    b=solve([[V(x**j) for x in nodes] for j in range(p)],moms)
    if strong and not factors:
        j=next(j for j in range(1,p) if (gcd(b[j],m)==1 if m else b[j]))
        nodes.append(nodes.pop(j)); b.append(b.pop(j))
    q=p-int(strong)
    H=[[V(x**j) for x in nodes[:q]] for j in range(q)]
    A=[solve(H,[V(x**(j+1)*moms[j]) if j<q-1 else 0 for j in range(q)])+[0]*int(strong)
       for x in nodes[:q]]
    if strong:
        x=nodes[-1]
        A.append(solve(H,[V(x**(j+1)*moms[j]) if j<q-1 else V(moms[p-1]*moms[p-2]*inv(b[-1]))
                          for j in range(q)])+[0])
    assert not any(A[0])
    assert not strong or all(row[-1]==0 for row in A)
    if p>2:assert [sum(row) for row in A]==[V(x) for x in nodes] if not m else [V(sum(row)) for row in A]==nodes
    def Aprod(u):return [dot(r,u) for r in A]
    # Verify full matrix nilpotence, not just tall-vector recurrence.
    for j in range(p):
        u=[int(i==j) for i in range(p)]
        for k in range(p):u=Aprod(u)
        assert not any(u)
    T,order=tree_types(p,False)
    U=[]; tf=[]
    for t,u in enumerate(T):
        v=[V(prod(U[j][i] for j in u)) for i in range(p)]
        tf.append(order[t]*prod(tf[j] for j in u))
        assert dot(b,v)==inv(V(tf[t]))
        U.append(Aprod(v))
    return (len(T),b[-1])

if __name__=='__main__':
    cols=0
    for p in range(2,10):
        for m in (0,11,121,143,242*13+1):
            if m and gcd(factorial(p),m)!=1:continue
            for strong in (False, True):
                if strong and m not in (0,11,121,143):continue
                n,bb=test(p,m,strong, (11,13) if m==143 else None)
                cols+=n
                print('p',p,'ring',m or 'Q','endpoints',1+int(strong),'profiles',n,'last weight',bb)
    print('total',cols)
    assert test(4,95,True,(5,19))==(8,56)
    print('Z/95Z order four: distinct CRT terminal choices, eight conditions, terminal weight 56 a unit.')
