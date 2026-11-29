"""Exact independent replay of the seven physical rows, Python stdlib only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

class Q5:
    """The real embedding a+b sqrt(5), with exact signs."""
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        if isinstance(a,Q5): self.a,self.b=a.a,a.b
        else: self.a,self.b=F(a),F(b)
    def __add__(x,y):
        y=Q5(y);return Q5(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return Q5(-x.a,-x.b)
    def __sub__(x,y):return x+-Q5(y)
    def __rsub__(x,y):return Q5(y)+-x
    def __mul__(x,y):
        y=Q5(y);return Q5(x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def inv(x):
        n=x.a*x.a-5*x.b*x.b
        assert n
        return Q5(x.a/n,-x.b/n)
    def __truediv__(x,y):return x*Q5(y).inv()
    def __rtruediv__(x,y):return Q5(y)*x.inv()
    def __pow__(x,n):
        assert n>=0
        if not n:return Q5(1)
        y=x**(n//2);return y*y*(x if n%2 else 1)
    def __eq__(x,y):
        y=Q5(y);return x.a==y.a and x.b==y.b
    def __repr__(x):
        return str(x.a) if not x.b else f"({x.a})+({x.b})sqrt5"
    def sign(x):
        if not x.a:return (x.b>0)-(x.b<0)
        if not x.b or x.a*x.b>0:return (x.a>0)-(x.a<0)
        if x.a*x.a>5*x.b*x.b:return (x.a>0)-(x.a<0)
        return (x.b>0)-(x.b<0)

r=Q5(0,1)
u=(1-r/5)/2
v=(1+r/5)/2
c=[Q5(0),Q5(F(1,10)),Q5(F(1,5)),u,v,Q5(1),Q5(1)]
h=[Q5(0),Q5(0),Q5(0),r-1,-r-1,Q5(10),Q5(0)]
beta=[Q5(F(1,100)),Q5(F(-7,800),F(197,2400))]
assert all(z.sign() for z in beta)
E4=Q5(F(-61,37500),F(197,300000))
E5=(Q5(F(-3889,3000000),F(197,250000)),Q5(F(-1,500)))
# These are A_ij / h_i on the ghost-to-ghost subblock.
taps=[
 [Q5(F(-47,1200),F(7,750))],
 [Q5(F(-197,1200),F(-197,3000)),Q5(F(1,8),F(-3,40))],
 [Q5(F(-47,1200),F(-61,1500)),Q5(F(1,8),F(-1,40)),Q5(0)]]
A=[[Q5(0) for _ in c] for _ in c]
for j in (1,2):
    A[j][0]=A[j][j]=c[j]/2
for i in range(3):
    j=i+3
    A[j][1],A[j][2]=[h[j]*x for x in beta]
    A[j][3:j+1]=[h[j]*x for x in taps[i]]
    A[j][0]=c[j]-sum(A[j][1:])
A[6]=list(map(Q5,map(F,['1/12','0','0','5/12','5/12','1/12','0'])))

def mul(x,y):return sum(a*b for a,b in zip(x,y))
def action(z):return [mul(row,z) for row in A]
def birth(m):return [m*x-y**m for x,y in zip(action([z**(m-1) for z in c]),c)]
assert all(A[i][j]==0 for i in range(7) for j in range(i+1,7))
assert action([Q5(1)]*7)==c
assert birth(2)==[0]*7
assert all(birth(3)[i]==0 for i in (0,3,4,5,6))
assert birth(3)[1].sign() and birth(3)[2].sign()
for m in range(2,7):
    assert birth(m)[6]==0
for j in range(3,6):
    assert h[j]==80*c[j]**2-90*c[j]+20
    for i in (1,2):
        assert A[j][i]==h[j]*beta[i-1]
    assert birth(4)[j]==4*h[j]*E4
    assert birth(5)[j]==5*h[j]*(E5[0]+E5[1]*c[j])
assert E4.sign() and E5[1].sign()
Ah=action(h)
Ach=action([p*q for p,q in zip(c,h)])
assert Ah[6]==Ach[6]==0
left,right=(Ah[i]/h[i] for i in (3,4))
slope=(right-left)/(v-u)
intercept=left-slope*u
assert Ah[5]/h[5]==intercept+slope
assert all(A[6][j]==0 for j in (1,2))
print("literal early flags: C(2), two dirty C(3) residuals, nonzero affine E4/E5,")
print("both anchored h actions and the three-site affine ghost action")
print("Ah/h",intercept,slope)
print("dirty taps",*beta)
print("weights",*A[6])

# Independent rooted enumeration, including the first omitted bush.
T={1:[()]}
size={():1}; gamma={():1}; phi={():[Q5(1)]*7}
def multisets(pool,total,start=0):
    if total==0:
        yield ()
        return
    for i in range(start,len(pool)):
        q=pool[i]
        m=size[q]
        if m>total:break
        for z in multisets(pool,total-m,i):
            yield (q,)+z

for m in range(1,8):
    if m>1:
        pool=[z for k in range(1,m) for z in T[k]]
        T[m]=list(multisets(pool,m-1))
        for t in T[m]:
            size[t]=m
            gamma[t]=m
            stage=[Q5(1)]*7
            for child in t:
                gamma[t]*=gamma[child]
                a=action(phi[child])
                stage=[x*y for x,y in zip(stage,a)]
            phi[t]=stage
    defect=[gamma[t]*mul(A[6],phi[t])-1 for t in T[m]]
    print("rooted size",m,"tests",len(T[m]),"nonzero",sum(z!=0 for z in defect))
    if m<=6:assert all(z==0 for z in defect)
    else:
        bush=((),)*(m-1)
        assert gamma[bush]*mul(A[6],phi[bush])-1==F(1,300)
