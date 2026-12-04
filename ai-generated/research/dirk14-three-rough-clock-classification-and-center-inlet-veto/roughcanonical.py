import sympy as s
t,y,z,r=s.symbols('t y z r')
fac=s.factor
p=y**3*(y-2)/(1-2*y)
J=lambda k,x,v:(x**(k+1)-v)/(k+1)
l2=s.Matrix([[1,y],[1,y**2]]).inv()*s.Matrix([J(1,y,p),J(2,y,p)])
eta=fac((l2[0]+y**4*l2[1]-J(4,y,p))/(p*(y-1)))
zet=fac((l2[0]+p*l2[1])/(p*(y-1)))
def intpoly(f,a):
 return sum([q*a**(m[0]+1)/(m[0]+1)for m,q in s.Poly(f,t).terms()])
def I(f):return intpoly(f,z)-r*intpoly(f,1)
B=t*(t-1)*(t-y)*(t-z)
g0=fac(I(B)+eta*r*(z-1));num,den=s.fraction(g0)
pr=fac(-num.subs(r,0)/s.diff(num,r))
# Cardinal basis for the input mark on nodes {0,1,y,z}.
def li(v,nd):
 return s.prod([(t-h)/(v-h) for h in nd])
gg=li(1,[0,y,z])+p*li(y,[0,1,z])+r*li(z,[0,1,y]);e=I(gg)-zet*r*(z-1)
if __name__=='__main__':
 print('py',p,'l2',*[fac(v)for v in l2],'eta,zeta',eta,zet,flush=True)
 print('g0',g0,'r',pr,flush=True)
 ee=fac(e.subs(r,pr));print('third',ee,flush=True)
