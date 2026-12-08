from itertools import permutations,combinations
from collections import Counter
from math import isqrt
# GF(p^2) represented by pair [a,b] modulo s^2=A*s+B when needed.
class Field:
    def __init__(self,p,A=0,B=0):
        self.p=p; self.A=A%p; self.B=B%p
    def c(self,x):
        return (x%self.p,0)
    def add(self,a,b):p=self.p;return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    def neg(self,a):p=self.p;return(-a[0]%p,-a[1]%p)
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        p=self.p
        return ((a[0]*b[0]+self.B*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0]+self.A*a[1]*b[1])%p)
    def inv(self,a):
        p=self.p
        # conjugate of s=A-s
        c=((a[0]+self.A*a[1])%p,-a[1]%p)
        n=self.mul(a,c)
        assert n[1]==0 and n[0]
        k=pow(n[0],-1,p)
        return (c[0]*k%p,c[1]*k%p)
    def div(self,a,b):return self.mul(a,self.inv(b))
    def pow(self,a,n):
        z=self.c(1)
        while n:
            if n&1:z=self.mul(z,a)
            a=self.mul(a,a);n//=2
        return z
    def sum(self,L):
        a=(0,0)
        for x in L:a=self.add(a,x)
        return a
    def prod(self,L):
        a=(1,0)
        for x in L:a=self.mul(a,x)
        return a
    def zero(self,a):return a==(0,0)
    def poly(self,p,x):
        a=(0,0)
        for v in reversed(p):a=self.add(self.mul(a,x),v)
        return a
    def pmul(self,a,b):
        c=[(0,0)]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):c[i+j]=self.add(c[i+j],self.mul(u,v))
        return c
    def integrate(self,p):
        return [(0,0)]+[self.div(v,self.c(i+1)) for i,v in enumerate(p)]
    def rank(self,M):
        M=[list(r) for r in M];rank=0
        for j in range(len(M[0])):
            i=next((i for i in range(rank,len(M)) if not self.zero(M[i][j])),None)
            if i is None:continue
            M[rank],M[i]=M[i],M[rank]
            k=self.inv(M[rank][j]);M[rank]=[self.mul(k,x) for x in M[rank]]
            for i in range(rank+1,len(M)):
                k=M[i][j]
                if not self.zero(k):M[i]=[self.sub(u,self.mul(k,v)) for u,v in zip(M[i],M[rank])]
            rank+=1
        return rank

def roots_D(p):
    coef=[429,-1287,1485,-825,225,-27,1]
    r=[]
    for x in range(p):
        val=0
        for k in coef:val=(val*x+k)%p
        if val==0:r.append(x)
    assert len(r)==6 and 0 not in r and 1 not in r
    return r+[1]

def solve_case(F,X,sigma_index):
    z=F.c(0); one=F.c(1)
    # X first5 proper, sigma index among first3
    if len(set(X))!=5 or z in X:return 'collision'
    a,b,c=X[:3]
    p0=F.pmul([z,one],F.pmul([F.neg(a),one],[F.neg(b),one]));J=F.integrate(p0)
    if any(F.zero(F.poly(J,x)) for x in X[:3]):return 'head-den'
    r=[F.inv(F.poly(J,x)) for x in X[:3]]
    # param q=r4, v=r5. use expressions in coefficients (const,q,v).
    R=[(r[0],z,z),(r[1],z,z),(r[2],z,z),(z,one,z),(z,z,one)]
    def add(A,B):return tuple(F.add(a,b) for a,b in zip(A,B))
    def smul(a,B):return tuple(F.mul(a,b) for b in B)
    def sumv(L): 
        a=(z,z,z)
        for v in L:a=add(a,v)
        return a
    grid3=[i for i in range(4) if i!=sigma_index]
    grid4=[i for i in range(5) if i!=sigma_index]
    def dd(I):
        return {i:F.inv(F.prod(F.sub(X[i],X[j]) for j in I if j!=i)) for i in I}
    d3,d4=dd(grid3),dd(grid4)
    def prim_sum(p,I,D):
        JP=F.integrate(p)
        return sumv(smul(F.mul(D[i],F.poly(JP,X[i])),R[i]) for i in I)
    # quartic scalar cardinal on first four
    cards=[]
    for i in range(4):
        P=[z,one]
        for j in range(4):
            if i!=j:P=F.pmul(P,[F.neg(X[j]),one])
        v=F.poly(P,X[i]);cards.append([F.div(q,v) for q in P])
    P=[z,one]
    for j in range(4):P=F.pmul(P,[F.neg(X[j]),one])
    E=prim_sum(P,grid4,d4)
    if F.zero(E[2]):return 'r5-den'
    # solve E0+E1 q+E2 v=0; v=v0+v1 q
    v0=F.div(F.neg(E[0]),E[2]);v1=F.div(F.neg(E[1]),E[2])
    if F.zero(v0) and F.zero(v1):return 'r5zero' # modulo only
    def subst(V):return (F.add(V[0],F.mul(V[2],v0)),F.add(V[1],F.mul(V[2],v1)))
    def mark_poly(I,D,m,sub=False):
        # sum_i [x_i^m * (J card_i DD)], divided by r_i, then times q
        out=[z,z,z]
        for i,P in enumerate(cards):
            S=prim_sum(P,I,D)
            S=subst(S) if sub else S[:2]
            k=F.pow(X[i],m)
            if i<3:
                k=F.div(k,r[i])
                out[1]=F.add(out[1],F.mul(k,S[0]));out[2]=F.add(out[2],F.mul(k,S[1]))
            else:
                out[0]=F.add(out[0],F.mul(k,S[0]));out[1]=F.add(out[1],F.mul(k,S[1]))
        return out
    Q=[mark_poly(grid3,d3,0),mark_poly(grid4,d4,0,True),mark_poly(grid4,d4,1,True)]
    # 3 quadratics times 1,q,q^2; full P4 rank5.
    Rmat=[]
    for q in Q:
        for k in range(3):Rmat.append([z]*k+q+[z]*(2-k))
    rank=F.rank(Rmat)
    return 'full' if rank==5 else ('rank',rank,tuple(Q),v0,v1)

if __name__=='__main__':
    for p,expected in [(1237,1720),(1361,1580)]:
        assert all(p%d for d in range(2,isqrt(p)+1)) and 429%p
        g=roots_D(p);SQ={}
        for v in range(p):SQ.setdefault(v*v%p,[]).append(v)
        C=Counter();fail=[]
        # sigma third; unordered a,b
        for A,B in combinations(g,2):
            den=(A*A-4*A*B+B*B)%p
            if not den:
                C['sigma-den']+=1;continue
            sig=-A*B*(A+B)*pow(den,-1,p)%p
            F=Field(p)
            for d,e in permutations([x for x in g if x not in (A,B)],2):
                X=list(map(F.c,[A,B,sig,d,e]));res=solve_case(F,X,2)
                k=res if isinstance(res,str) else str(res[:2]);C[k]+=1
                if k!='full' and len(fail)<10:fail.append((2,[A,B,sig,d,e],k,res))
        # sigma first; second/third grid ordered
        for B,C0 in permutations(g,2):
            den=(B+C0)%p
            if not den:
                C['sigma-den']+=1;continue
            A=-(B*B-4*B*C0)*pow(den,-1,p)%p
            B0=-B*B*C0*pow(den,-1,p)%p # sigma^2=A*sigma+B0
            disc=(A*A+4*B0)%p
            sr=SQ.get(disc)
            if sr:
                vals=[(Field(p),((A+t)*pow(2,-1,p)%p,0)) for t in sr]
            else:
                vals=[(Field(p,A,B0),(0,1))]
            for F,sig in vals:
                for d,e in permutations([x for x in g if x not in (B,C0)],2):
                    X=[sig,*map(F.c,[B,C0,d,e])];res=solve_case(F,X,0)
                    k=res if isinstance(res,str) else str(res[:2]);C[k]+=1
                    if k!='full' and len(fail)<10:fail.append((0,[sig,B,C0,d,e],k,res))
        assert C=={'full':expected} and not fail,(p,C,fail)
        print(f'p={p}: {expected} complete root/role representatives, all clocks and denominators nonzero, all Macaulay ranks 5.')
