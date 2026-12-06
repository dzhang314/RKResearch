from bv import generate,reference
def partitions(m,k,desc):
    w=[]
    def rec(m,k,cap):
        if not k:
            assert m==0
            yield w
            return
        lo=(m+k-1)//k
        hi=min(cap,m-k+1)
        for q in (range(hi,lo-1,-1) if desc else range(lo,hi+1)):
            w.append(q)
            yield from rec(m-q,k-1,q)
            w.pop()
    yield from rec(m,k,m)
def root_degree(w):
    m=len(w)
    k=0
    while m:
        m-=w[k]
        k+=1
    return k
def degree_order(n,visit,desc=False):
    if n==1:visit([]);return 1
    c=0
    for k in (range(n-1,0,-1) if desc else range(1,n)):
        for p in partitions(n-1,k,desc):
            c+=generate(n,visit,desc,True,p)
    return c
for n,expected in enumerate(reference(16),1):
    expected.sort(key=lambda w:(root_degree(w),w))
    for d in [False,True]:
        i=0
        def visit(w):
            global i
            assert tuple(w)==expected[-1-i if d else i],(n,i,w,expected[-1-i if d else i])
            i+=1
        c=degree_order(n,visit,d)
        assert i==len(expected)
    print(n,len(expected),c,round(c/len(expected),6),flush=True)
