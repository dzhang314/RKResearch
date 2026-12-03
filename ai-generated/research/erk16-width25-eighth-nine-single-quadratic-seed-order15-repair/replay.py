"""Check the two tree shapes and signs over Z on a non-order-16 test matrix.

No order-16 tableau or bound is certified by this finite check; its purpose
is to catch an omitted tree shape, sign, or clock factor in the exact proof.
"""

def tree_levels(n_max):
    # Sort children in nondecreasing size, and then by enumeration index.
    size, children, level = [], [], [[] for _ in range(n_max+1)]
    for n in range(1, n_max+1):
        def multiset(budget, first, seq):
            if budget == 0:
                yield tuple(seq)
                return
            for j in range(first, len(size)):
                v = size[j]
                if v > budget:
                    break
                yield from multiset(budget-v, j, seq+[j])
        start = len(children)
        new = list(multiset(n-1, 0, []))
        children.extend(new)
        size.extend([n] * len(new))
        level[n] = list(range(start, len(children)))
    return size, children, level

def mv(m, x):
    return tuple(sum(a*x[j] for j,a in row) for row in m)
def diagprod(cols, width):
    if not cols: return (1,)*width
    if len(cols)==1: return cols[0]
    if len(cols)==2: return tuple(a*b for a,b in zip(*cols))
    y=cols[0]
    for z in cols[1:]: y=tuple(a*b for a,b in zip(y,z))
    return y

def main():
    size, kids, levels = tree_levels(16)
    assert len(levels[14]) == 32973 and len(levels[16]) == 235381
    # One-based labels: j=15, i=14, t=16.  The prefix has clock 2;
    # the terminal has clock 1.  lambda=e15^T-e14^T, weights b15=b16=1.
    # The rows at sites 14 and 15 agree on every tree of size <=14.
    A = [[]] + [[(i-1,2)] for i in range(1,15)] + [[(0,2),(14,-1)]]
    # In B+ redirect access to 15 to 14, then add lambda*A*R to row 16.
    # lambda*A*R=2e14^T-2e13^T.
    B = [[]] + [[(i-1,2)] for i in range(1,14)] + [[(0,2),(13,1),(12,-2)]]
    actionA, actionB, lam = [], [], []
    cacheA, cacheB = {}, {}
    counts, nonzero, fails = [0,0,0], [0,0,0], []
    for i, ch in enumerate(kids):
        x = diagprod([actionA[j] for j in ch],16)
        z = diagprod([actionB[j] for j in ch],15)
        l = x[14] - x[13]
        lam.append(l)
        if size[i] <= 14:
            assert l==0 and z==x[:14]+x[15:]
        if size[i] <= 15:
            assert z[13]+z[14]==x[14]+x[15]
            # Only these trees can be children of an order-16 root.
            if x not in cacheA: cacheA[x]=mv(A,x)
            if z not in cacheB: cacheB[z]=mv(B,z)
            actionA.append(cacheA[x]); actionB.append(cacheB[z])
            continue
        diff = z[13]+z[14]-(x[14]+x[15])
        # Here y15*b15 = (1-2)*1 = -1.
        if len(ch)==1 and len(kids[ch[0]])==1:
            cat=0
            w=kids[ch[0]][0]
            assert size[w]==14
            predicted=lam[ch[0]]
            if diff!=0: fails.append((w,0,diff))
        elif len(ch)==2 and ch[0]==0 and size[ch[1]]==14:
            cat=1
            w=ch[1]
            predicted=-(actionA[w][14]-actionA[w][13])
            if diff!=0: fails.append((w,1,diff))
        else:
            cat=2; predicted=0
        assert diff == predicted
        counts[cat]+=1
        nonzero[cat]+=(diff!=0)
    assert counts==[32973,32973,169435]
    assert nonzero==[1,1,0] and len(fails)==2
    assert fails[0][0]==fails[1][0] and fails[0][2]+fails[1][2]==0
    print("Tree shapes at size 16: 32973 two extensions, 32973 leaf plus long child, 169435 others.")
    print("Toy integer tableau: every rooted output agrees through size 15.")
    print("Toy integer tableau: all 235381 predicted size-16 differences agree; one pair is nonzero with opposite signs.")
if __name__=='__main__': main()
