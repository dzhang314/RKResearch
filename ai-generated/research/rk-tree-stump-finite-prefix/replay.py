from itertools import combinations
from fractions import Fraction
from math import prod

def trees(p):
    by_order = [[()]]
    all_t = [()]
    order = {():1}
    for n in range(2,p+1):
        def forests(left,start):
            if left == 0:
                yield ()
                return
            for i in range(start,len(all_t)):
                t=all_t[i]
                if order[t] > left:
                    break
                for rest in forests(left-order[t],i):
                    yield (t,)+rest
        level=list(forests(n-1,0))
        for t in level: order[t]=n
        by_order.append(level)
        all_t.extend(level)
    return all_t,order

def arithmetic(q):
    return (lambda a:a%q,lambda a,b:a*pow(b%q,-1,q)%q) if q else (Fraction,lambda a,b:Fraction(a)/b)

def cardinal_weights(nodes,q):
    red,div=arithmetic(q)
    b=[]
    for i,x in enumerate(nodes):
        coeff=[red(1)]
        for j,y in enumerate(nodes):
            if i==j: continue
            new=[red(0)]*(len(coeff)+1)
            for k,a in enumerate(coeff):
                new[k]=red(new[k]-a*y)
                new[k+1]=red(new[k+1]+a)
            coeff=[div(a,x-y) for a in new]
        b.append(red(coeff[0]+(coeff[1] if len(coeff)>1 else 0)))
    return b

def check(nodes,q,p,diagonal):
    red,_=arithmetic(q)
    n=len(nodes)
    A=[[red(nodes[i] if (i==j if diagonal else j==0 and i>0) else 0)
        for j in range(n)] for i in range(n)]
    b=cardinal_weights(nodes,q)
    assert [red(sum(row)) for row in A]==nodes
    T,order=trees(p)
    w={}
    for t in T:
        w[t]=[red(prod(sum(A[i][j]*w[u][j] for j in range(n)) for u in t)) for i in range(n)]
        assert red(sum(x*y for x,y in zip(b,w[t])))==int(order[t]<=2),(q,p,diagonal,t)
    return len(T)

def rational_diagonal(r):
    if r==1: return [Fraction(1)]
    y=[Fraction(i) for i in range(2,r+1)]
    y.append(1-sum(y))
    assert len(set(y))==r and 0 not in y
    return [1/z for z in y]

tableaux=assertions=0
for p in range(2,11):
    for diag,nodes in [(False,list(map(Fraction,range(p)))),(True,rational_diagonal(p-1))]:
        assertions+=check(nodes,0,p,diag)
        tableaux+=1
print(f'Q: {tableaux} ERK/DIRK tableaux, {assertions} tree assertions through order 10.')
total_t=total_a=subsets=0
for q in (2,3,5,7,11,13,17,19,23,29,31,37):
    t=a=0
    for p in range(2,min(q,9)+1):
        a+=check(list(range(p)),q,p,False)
        t+=1
        # For larger fields find a witness without enumerating all subsets.
        cand=None
        for y in combinations(range(1,q),p-1):
            if sum(y)%q==1:
                cand=list(y);break
        if cand:
            a+=check([pow(z,-1,q) for z in cand],q,p,True)
            t+=1
        if q<=11:
            # Independently verify the reciprocal criterion using interpolation
            # and the next-degree moment on every possible nonzero node set.
            for nodes in combinations(range(1,q),p-1):
                b=cardinal_weights(nodes,q)
                actual=sum(w*pow(x,p-1,q) for x,w in zip(nodes,b))%q
                target=int(p==2)
                pred=sum(pow(x,-1,q) for x in nodes)%q==1
                assert (actual==target)==pred
                subsets+=1
    assert all(pow(x,q,q)==x for x in range(q))
    total_t+=t
    total_a+=a
    print(f'F{q}: {t} tableaux, {a} tree assertions.')
print(f'Finite fields: {total_t} tableaux, {total_a} tree assertions; {subsets} reciprocal-condition subsets.')
