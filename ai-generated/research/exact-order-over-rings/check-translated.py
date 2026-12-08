from functools import lru_cache
from math import prod
P=101
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
trees={1:[()]}
for n in range(2,9):
    candidates=sorted(sum((trees[k] for k in range(1,n)),[]))
    def forests(left,start):
        if not left:yield ()
        else:
            for i in range(start,len(candidates)):
                t=candidates[i]
                if size(t)<=left:
                    for f in forests(left-size(t),i):yield (t,)+f
    trees[n]=list(forests(n-1,0))
def basis(xs,j):
    b=[1]; den=1
    for i,x in enumerate(xs):
        if i==j:continue
        c=[0]*(len(b)+1)
        for k,v in enumerate(b):c[k]-=x*v;c[k+1]+=v
        b=c;den=den*(xs[j]-x)%P
    return [v*pow(den,-1,P)%P for v in b]
def ev(b,c):return sum(v*pow(c,k,P) for k,v in enumerate(b))%P
def integ(b,c):return sum(v*pow(c,k+1,P)*pow(k+1,-1,P) for k,v in enumerate(b))%P
def tableau(p,g,exact=False):
    rows=[{0:g},{0:1,1:g}]; last=[0,1]
    if p==2 and exact: rows.append({0:2,2:g});last.append(2)
    for k in range(3,p+1):
        B=[basis([g+j for j in range(k-1)],j) for j in range(k-1)]
        new=[]
        for i in range(k+int(exact and k==p)):
            c=g+i;row={j:(integ(b,c)-g*ev(b,c))%P for j,b in zip(last,B)}
            row[len(rows)]=g;new.append(len(rows));rows.append(row)
        last=new
    if exact:
        w={j:sum(v*pow(m+1,-1,P) for m,v in enumerate(basis([g+i for i in range(p+1)],k)) if m<p)%P for k,j in enumerate(last)}
    else:
        w={j:integ(basis([g+i for i in range(p)],k),1) for k,j in enumerate(last)}
    return rows,w
count=0
for p in range(2,9):
    for g in (0,1,-2):
        A,b=tableau(p,g)
        assert len(A)==p*(p+1)//2-1
        @lru_cache(None)
        def phi(t):
            v=[1]*len(A)
            for c in t:
                u=phi(c);v=[a*sum(x*u[j] for j,x in row.items())%P for a,row in zip(v,A)]
            return v
        for k in range(1,p+1):
            for t in trees[k]:
                assert fac(t)*sum(v*phi(t)[i] for i,v in b.items())%P==1
                count+=1
print('checks:',count)
print('stage counts:',*(p*(p+1)//2-1 for p in range(2,9)))

lo=bad=0
for p in range(1,9):
    for g in (0,1,-2):
        A,b=tableau(p,g,exact=True)
        assert len(A)==(2 if p==1 else p*(p+1)//2)
        @lru_cache(None)
        def phi(t):
            v=[1]*len(A)
            for c in t:
                u=phi(c);v=[a*sum(x*u[j] for j,x in row.items())%P for a,row in zip(v,A)]
            return v
        for k in range(1,p+1):
            for t in trees[k]:
                assert fac(t)*sum(v*phi(t)[i] for i,v in b.items())%P==1
                lo+=1
        assert sum(v*phi(((),)*p)[i] for i,v in b.items())%P==0
        bad+=1
print('exact-order lower checks:',lo,'zero bush:',bad)
print('exact-order stage counts:',2,*(p*(p+1)//2 for p in range(2,9)))

# A finite family of final grids at the smaller width.
cases=0
largest=0
for mod in (5,7,11,13,17,19,23):
    for p in range(3,mod):
        vals=[]
        for h in range(p+1):
            poly=[1]
            for j in range(p):
                new=[0]*(len(poly)+1)
                for k,c in enumerate(poly):
                    new[k]=(new[k]-(h+j)*c)%mod
                    new[k+1]=(new[k+1]+c)%mod
                poly=new
            E=(1+(p+1)*sum(poly[k]*pow(k+1,-1,mod) for k in range(p)))%mod
            vals.append(E)
        assert any(vals)
        largest=max(largest,vals.count(0))
        cases+=1
    for g in range(mod):
        vals=[(1-3*g-3*t*pow(2,-1,mod)+3*g*g+3*g*t)%mod for t in (1,-1)]
        assert any(vals)
        cases+=1
assert cases==169
print('choice-based exact-order cases:',cases,'largest number of zero shifts:',largest)
