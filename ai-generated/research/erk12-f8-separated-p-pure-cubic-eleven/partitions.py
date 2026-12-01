"""Independent multiset-partition census, not the literal leaf-graft loop."""
from split import assembly, AZ, AO, qdot, K
from math import prod

A,b=assembly()
# Integer IDs assigned by size; each tree is the multiset of direct child IDs.
trees=[(1,1,())]
L=[[sum(row,AZ) for row in A]]
def children(n,start,stop):
    if n==0:
        yield ()
    else:
        for j in range(start,stop):
            s=trees[j][0]
            if s>n:break
            for nxt in children(n-s,j,stop):
                yield (j,)+nxt

assert sum(b,AZ)==AO
counts=[1]
for n in range(2,12):
    stop=len(trees)
    for ch in children(n-1,0,stop):
        den=n*prod(trees[t][1]for t in ch)
        f=[prod(L[t][i]for t in ch) for i in range(20)]
        assert qdot(b,f)*den==AO,(n,ch)
        trees.append((n,den,ch))
        L.append([qdot(row,f)for row in A])
    counts.append(len(trees)-stop)
assert counts==[1,1,2,4,9,20,48,115,286,719,1842]
assert len({r[2]for r in trees})==len(trees)==3047
cl={r[2]:i for i,r in enumerate(trees)}
oldbush=cl[(0,)*5]
fail=(0,)*5+(oldbush,)
assert 1+sum(trees[t][0] for t in fail)==12
f=[prod(L[t][i]for t in fail)for i in range(20)]
q=12*prod(trees[t][1]for t in fail)*qdot(b,f)-AO
assert q!=AZ
print('independent child-multiset partition 3047 exact, fixed true size12 bush-extension defect',K.to_sympy(q).evalf(13),flush=True)
