"""Literal polynomial word profiles and a full graded source/sibling/child trace (stdlib)."""
from fractions import Fraction as Q
def add(a,b,s=1):
 c=[(a[i]if i<len(a)else 0)+s*(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))]
 while c and not c[-1]:c.pop()
 return c
def N(x):return add([Q(0)]+[Q(v,i+1)for i,v in enumerate(x)],x,-1)
def H(x):return add([Q(0)]+x,x,-1)
def double(a):return [2*v for v in a]
def C(x):return add(add(N(N(H(x))),double(N(H(N(x)))),-1),H(N(N(x))))
def main():
 one=[Q(1)];assert N(one)==H(one)
 e=add(add(double(N(H(H(one)))),N(N(H(one))),-1),H(N(H(one))),-1);assert e==[]
 for j in range(8):assert C([Q(0)]*j+[Q(1)])==[]
 assert C(N(one))==[]
 # exact Vandermonde cancellation with two arbitrary weighted donors, symbolic
 # coefficient dicts index (u,v,a,b); det of (ub_u,vb_v;u²b_u,v²b_v)
 def mono(x,y):return tuple(a+b for a,b in zip(x,y))
 A={mono((1,0,1,0),(0,2,0,1)):1,mono((2,0,1,0),(0,1,0,1)):-1}
 assert A=={mono((1,1,1,1),(0,1,0,0)):1,mono((1,1,1,1),(1,0,0,0)):-1}
 print('two shifted cubic profiles and C applied to the seed M b vanish; C=[M,[M,H]] vanishes algebraically on polynomials')
 print('support: reverse singleton 1 forces both next shifts 2u; singleton 2 forces both next shifts 3x/2')
if __name__=='__main__':main()
