import sympy as z,itertools as it
p,q,w,h,x=z.symbols('p q w h x');t=p/2
def integ(f):
 return sum(b/z.Integer(i+1) for (i,),b in z.Poly(f,x).terms())
def J(f):
 return sum(b*x**(i+1)/z.Integer(i+1) for (i,),b in z.Poly(f,x).terms())
u=x**2*(x-p)**2; V=J(u); ur=(1-x)**2*(x-q)**2
N,D=z.fraction(z.cancel(integ((x*u-V)*ur)/integ(u*ur)))
replay=[]
for same in [False,True]:
 if not same:
  D0=D;N0=N; qs=q; xx=q
  H=x*(1-x)*(x-t)*(x-p)*(x-q)*(x-(1+q)/2)
 else:
  qs=p-1; D0=D.subs(q,qs); N0=N.subs(q,qs); xx=h
  H=x*(1-x)*(x-t)*(x-p)*(x-qs)*(x-h)
 aa=[z.Poly(integ(H*(D0*x-N0)*x**j),p,xx,domain=z.QQ).clear_denoms()[1].primitive()[1].as_expr() for j in range(3)]
 rr=[z.resultant(f,g,xx) for f,g in it.combinations(aa,2)]
 gcd=z.gcd_list(rr)
 print(same, [(z.degree(f,p),k, f if z.degree(f,p)<7 else '-') for f,k in z.factor_list(gcd)[1]],flush=True)
 replay.append((H,D0,N0,xx,aa,rr,gcd))
H,D0,N0,xx,aa,rr,gcd=replay[0];P8=z.factor_list(gcd)[1][0][0]; sub=z.subresultants(aa[0],aa[1],q)
def cmod(f): return z.Poly.from_dict({j:z.rem(c,P8,p) for j,c in z.Poly(f,q).terms()},q).as_expr()
print('P8',P8,'sub',[(z.degree(cmod(f),q)) for f in sub])
g=cmod(sub[-2]);g=cmod(g*z.invert(z.Poly(g,q).LC(),P8,p)); print('d2mod',z.degree(g,q),cmod(z.prem(D**2,g,q))==0,'Dmod',cmod(z.prem(D,g,q))==0)
assert z.degree(replay[1][-1],p)==0
assert z.degree(P8,p)==8 and z.Poly(P8,p).is_irreducible
assert z.degree(g,q)==1 and cmod(z.prem(D,g,q))==0
print('Both five-clock chronologies are excluded over ordered fields.')
