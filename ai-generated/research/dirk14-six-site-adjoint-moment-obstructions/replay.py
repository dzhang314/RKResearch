"""Polynomial determinants used in the last-six-site tests, with exact rational coefficients."""
from itertools import combinations
from sympy import Matrix, Rational as R, symbols, factor, fraction, primitive, resultant, cancel
b,x,t,L=symbols('b x t L')
def fdet(a,c,g):
 return factor(sum(a[i]*c[j]*c[k]*(g[k]-g[j])for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]))
# The regular all-marked five-site and four-site conditions.
m=[R(1)]
for j in range(1,6):m.append(factor(m[-1]*j/(1-j*b)))
f=[m[k+2]-x*m[k+1]for k in range(3)];g=[m[k+3]-x*m[k+2]for k in range(3)]
dg=24*(1+b*x)**2/((b-1)**3*(2*b-1)**3*(3*b-1)**3*(4*b-1)**2*(5*b-1))
assert cancel(fdet(f,g,[R(1,k+2)for k in range(3)])-dg)==0
# Add a sixth nonzero marked stage and use n_(k+1)=x*n_k+m_k.
n=[t]
for k in range(5):n.append(x*n[-1]+m[k])
ra=[[n[k],m[k],m[k+1],n[k+1]/(k+1)]for k in range(5)]
C=Matrix([z[1:3]for z in ra[:2]])
assert cancel(C.det()+1/((b-1)**2*(2*b-1)))==0
P=C.inv()*Matrix([[v[0],v[3]]for v in ra[:2]])
W=[]
for v in ra[2:]:
 w=Matrix([[v[0],v[3]]])-Matrix([v[1:3]])*P;W.append([factor(s)for s in w])
nums=[]
for i,j in ((0,1),(0,2)):
 z=factor(W[i][0]*W[j][1]-W[i][1]*W[j][0]);N,D=fraction(z)
 assert factor(D).subs(b,0)!=0
 # Take only numeric content; no clock-, pencil-, or moment-dependent factor discarded.
 c0,f=primitive(N,t);assert c0 in (1,2,-1,-2)
 nums.append(f)
assert factor(resultant(*nums,t))==62208*x**2*(b-1)**5*(2*b-1)*(b*x+1)**2
print('regular nonzero terminal marks: the last four require beta*xi+1=0; the sixth requires x=0 or beta*x+1=0')
# One measured zero mark at the fifth backward site, ordinary-integration normalization xi=1.
m=[X for X in [x**k*(x/(k+1)-L)for k in range(5)]]
assert fdet(m[1:4],m[2:5],[R(1,k+2)for k in range(3)])==-L**2*x**9/720
n=[t]
for k in range(5):n.append(x*n[-1]+R(1,k+1))
T=Matrix([[1,n[k],R(1,k+1),n[k+1]/(k+1)]for k in range(5)])
eqs=[fraction(factor(T[list(js),:].det(method='domain-ge')))[0]for js in [(0,1,2,3),(0,1,2,4)]]
assert factor(resultant(*eqs,t))==7776*x**2*(x-1)**6
print('one fifth-backward measured site: the endpoint correction vanishes; the sixth requires x=0 or x=1 after normalization')
print('the six distinct-clock configurations under the stated moment hypotheses are impossible; resonant all-marked pencils are not covered')
