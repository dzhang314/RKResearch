import sympy as s
k,w,x,R=s.symbols('k w x R');q=s.factor
def fs(x,R):
 f=[1]
 for m in [2,3,4]:f.append(x*f[-1] if m==4 else ((m+k)*x*f[-1]-k*R)/m)
 return list(map(q,f))
ft=fs(w,R);d=q(4*(w*ft[1]-R)-3*(w*ft[2]-R))
rt=q(-d.subs(R,0)/s.diff(d,R));ft=[q(v.subs(R,rt)) if hasattr(v,'subs')else v for v in ft];p=q((w*ft[1]-rt)/3);be=q(p/((1-w)*rt));nu=q((p-(w*ft[3]-rt)/5)/((1-w)*rt))
print("rt",rt,"p",p,"be",be,"nu",nu,flush=True)
f=fs(x,R);target=[(x*f[1]-R)/3,(x*f[2]-R)/4,(x*f[3]-R)/5+nu*(1-x)*R,be*(1-x)*R]
# after subtract first row, recover 3x3 matrix in T_t,R,const
a=[ft[2]-ft[1],ft[3]-ft[1],rt-ft[1]]
P=[q(v-target[0]) for v in target[1:]]
aa,bb,cc=[[q(v)for v in vals]for vals in [a,[s.diff(p,R)for p in P],[p.subs(R,0)for p in P]]]
D=q(aa[0]*q(bb[1]*cc[2]-bb[2]*cc[1])-aa[1]*q(bb[0]*cc[2]-bb[2]*cc[0])+aa[2]*q(bb[0]*cc[1]-bb[1]*cc[0]))
print('compatibility=',D,flush=True)
assert q(D+w*x*x*(k+2)**2*(k+3)*(x-w)**2*(w-1)*(x-1)/(30*((k+3)*w-4)*(k*(k+3)*w*w-2*k*w-2)))==0
W=4/(k+3);F=lambda x:[(k+2)*x/2,(k+2)*(k+3)*x*x/6,(k+2)*(k+3)*x**3/6]
t=F(W);p=q(W*t[0]/3);mu=q(1-W*t[2]/(5*p));aa=F(x)
M=s.Matrix([[t[0],1,x*aa[0]/3],[t[1],1,x*aa[1]/4],[t[2],1-mu,x*aa[2]/5]])
ds=q(M.det());assert q(ds+x*x*(k+2)**2*((k+3)*x-4)**2/(45*(k+3)**2))==0
assert q((k*(k+3)*W*W-2*k*W-2)-6*(k-1)/(k+3))==0
print('singular mu',mu,'determinant',ds,'regular D/B collision accounted for')
