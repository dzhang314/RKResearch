from sympy import *
x=symbols('x'); rat=Rational
leg=[Poly(legendre(j,2*x-1),x)for j in range(7)]
def K(z):return sum(((2*k+1)*f.eval(z)*f for k,f in enumerate(leg)),Poly(0,x))
def P0(e,bT):
 e=rat(e);bT=rat(bT); T=K(1);E=K(e);k=E.eval(0)/T.eval(0)
 P=k*T-E
 be=1/(k*k*T.eval(1)-2*k*T.eval(e)+E.eval(e)-k*k/bT)
 m=[1/rat(i+1)-bT-be*e**i for i in range(14)]
 G=Matrix(6,6,lambda i,j:m[i+j+1]);B=Matrix(6,1,lambda i,j:-m[i+7]); coeff=G.inv()*B
 H=Poly(x**6+sum(coeff[i]*x**i for i in range(6)),x);h=H.clear_denoms(convert=True)[1].primitive()[1]
 print('e,weights',e,bT,be,'ratio',k,'v polynomial',P.as_expr().factor(),'H',h.as_expr())
 print('real roots',h.count_roots(-oo,oo),'(0,1)',h.count_roots(0,1), 'signs rank pos leading principal', [sign(Matrix(i,i,lambda a,b:m[a+b]).det()) for i in range(1,8)],'H0, e, 1',h.eval(0),h.eval(e),h.eval(1))
 assert h.count_roots(0,1)==6 and h.gcd(h.diff()).degree()==0 and all(h.eval(v)!=0 for v in (0,e,1))
 assert all(Matrix(i,i,lambda a,b:m[a+b]).det()>0 for i in range(1,8))
 return e,bT,be,k,P,m,h
if __name__=='__main__':
 for e in (rat(1,2),rat(1,3),rat(3,4)):P0(e,-1)
