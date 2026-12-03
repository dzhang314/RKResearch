"""Small signed straight-line circuits and symbolic finite affine reductions."""
from flint import fmpz_poly as Z

class E:
    def __init__(self,k,a,b=None):self.k,self.a,self.b=k,a,b
    def __add__(self,v):
        v=O(v)
        if v.isn(0):return self
        if self.isn(0):return v
        if self.k==v.k=='n':return O(self.a+v.a)
        return E('+',self,v)
    __radd__=__add__
    def __sub__(self,v):
        v=O(v)
        if v.isn(0):return self
        if self.k==v.k=='n':return O(self.a-v.a)
        return E('-',self,v)
    def __rsub__(self,v):return O(v)-self
    def __neg__(self):return O(0)-self
    def __mul__(self,v):
        v=O(v)
        if self.isn(0) or v.isn(0):return O(0)
        if self.isn(1):return v
        if v.isn(1):return self
        if self.k==v.k=='n':return O(self.a*v.a)
        if self.k=='n':return E('k',self.a,v)
        if v.k=='n':return E('k',v.a,self)
        return E('*',self,v)
    __rmul__=__mul__
    def __pow__(self,n):
        if not n:return O(1)
        if n==1:return self
        return self*self**(n-1)
    def isn(self,v):return self.k=='n' and self.a==v
    def target(self,v):
        k,a,b=self.k,self.a,self.b
        if k=='n':return str(a) if a>=0 else '('+str(a)+')'
        if k=='v':return v(a)
        if k=='k':return f'((({a}:ℤ):K)*'+b.target(v)+')'
        return '('+a.target(v)+k+b.target(v)+')'
    def expr(self,look):
        k,a,b=self.k,self.a,self.b
        if k=='n':return '(.atom '+('[]' if not a else '['+str(a)+']')+')'
        if k=='v':return '(.atom ('+look(a)+'))'
        if k=='k':return f'(.coeff ({a}) '+b.expr(look)+')'
        f={'+':'.plus','-':'.minus','*':'.times'}[k]
        return '('+f+' '+a.expr(look)+' '+b.expr(look)+')'
    def data(self,look):
        k,a,b=self.k,self.a,self.b
        if k=='n':return Z([a]),abs(a)
        if k=='v':
            p=look(a);return p,sum(abs(int(c)) for c in p)
        if k=='k':
            z,v=b.data(look);return a*z,abs(a)*v
        z,w=a.data(look);u,t=b.data(look)
        if k=='+':return z+u,w+t
        if k=='-':return z-u,w+t
        return z*u,w*t
def O(s):return s if isinstance(s,E) else E('n' if isinstance(s,int) else 'v',s)
def vec(j,n):return [O(int(i==j)) for i in range(n)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(a,b):return [a*t for t in b]
ij=[(i,j) for i in range(4) for j in range(4-i)]
h,a,b,c,s,p,x=map(O,['h','a','b','c','s','p','x'])
def ms(r):u,v,w=r;return [-(a*v)+h*w,c*u-b*v,c*v-b*w]
def mp(r):u,v,w=r;return [h*v,h*w,c*u-b*v+a*w]
def mx(r):u,v,w=r;return [-(h*w),c*u-a*w,c*v-b*w]
def mt(r):u,v=r;return [-(h*v),b*u-a*v]
def determinant(r,t,v):
    return r[0]*(t[1]*v[2]-t[2]*v[1])-r[1]*(t[0]*v[2]-t[2]*v[0])+r[2]*(t[0]*v[1]-t[1]*v[0])
def program(kind):
    terms=[O('f'+str(k)) for k in range(10)]
    row=[O(0)]*(2 if kind=='two' else 3);weights=[O(0)]*(3 if kind=='sec' else 1)
    for ((i,j),f) in zip(ij,terms):
        if kind=='sec':
            ops=[ms]*i+[mp]*j
            r=vec(0 if not ops else 1 if i else 2,3);alpha=[O(0)]*3
            for op in ops[1:]:
                if op==ms:alpha=add([-r[1],-r[2],O(0)],scale(c*s,alpha))
                else:alpha=add([O(0),-r[1],-r[2]],scale(c*p,alpha))
                r=op(r)
            v=c**(2-max(0,i+j-1))
        else:
            n=2 if kind=='two' else 3;k=i+2*j;steps=max(0,k-(n-1))
            r=vec(min(k,n-1),n);alpha=[O(0)]
            for _ in range(steps):
                alpha=[-r[-1]+(b if n==2 else c)*x*alpha[0]]
                r=(mt if n==2 else mx)(r)
            v=2**i*(b if n==2 else c)**(7-n-steps)
        row=add(row,scale(f*v,r));weights=add(weights,scale(f*v,alpha))
    return row,weights
def offLead():return sum(O('f'+str(k))*(-a)**i*h**j*b**(3-i-j) for k,(i,j) in enumerate(ij))
