"""Small dense-polynomial primitives over arbitrary exact fields."""

def ar(Q):
    o,z=Q(1),Q(0)
    def mul(a,b):
        c=[z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
        return c
    def lin(a,b,s=o):
        return [(a[j]if j<len(a)else z)+s*(b[j]if j<len(b)else z)for j in range(max(len(a),len(b)))]
    def nod(ys):
        a=[o]
        for y in ys:a=mul(a,[-y,o])
        return a
    def ev(a,x):
        y=z
        for c in reversed(a):y=y*x+c
        return y
    def ip(a):
        return [z]+[x/(j+1)for j,x in enumerate(a)]
    def J(a,k=0):return sum(v/(i+k+1)for i,v in enumerate(a))
    def divat(a,x):
        b=list(a[1:])
        for j in range(len(b)-2,-1,-1):b[j]=b[j]+x*b[j+1]
        return b
    return mul,lin,nod,ev,ip,J,divat

def sum_poly(xs,lin):
    a=[]
    for x in xs:a=lin(a,x)
    return a
