from solve import *
ps,qs=g.ps,g.qs
ints=M([[g.I(q*p.integral())for p in ps]for q in leg[:7]]+[[Z]*3 for _ in range(3)])
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]
def gate(c,w,f,kk):
 e=[[p(c[i])+f[i]*q(c[i])/100 for p,q in zip(ps,qs)]for i in (9,10)]
 co=cross(*e)
 rhs=[r[0]for r in (ints*M([[v]for v in co])).tolist()]
 def col(i,var):
  return ([q(c[i])for q in leg[:7]]+[f[i]*q(c[i])for q in leg[:3]] if var==0 else
  [q.derivative()(c[i])for q in leg[:7]]+[f[i]*q.derivative()(c[i])for q in leg[:3]]if var=='c' else [Z]*7+[q(c[i])for q in leg[:3]])
 cols=M([col(i,0)for i in range(11,20)]).transpose().tolist();mat=M(cols[:9])
 iv=mat.inv();u=[-x for x in (M([cols[9]])*iv).tolist()[0]]+[O]
 alpha=g.sole(mat,rhs[:9]);H=g.dot(u,rhs)
 ui=(M([u])*ints).tolist()[0]
 deriv=[]
 for t,i in kk:
  if t=='b':dh=Z
  elif i>=11:dh=-alpha[i-11]*g.dot(u,col(i,t))
  else:
   de=[p.derivative()(c[i])+f[i]*q.derivative()(c[i])/100 if t=='c' else q(c[i])/100 for p,q in zip(ps,qs)]
   dc=cross(de,e[1])if i==9 else cross(e[0],de)
   dh=g.dot(ui,dc)
  deriv.append(dh)
 return H,deriv
def total(u,kk,par,only=False):
 z,D=vals(u,kk,par,only);c,w,f=full(u,kk,par);H,dh=gate(c,w,f,kk)
 return M(z.tolist()+[[H]]),None if only else M(D.tolist()+[dh])
bb=[('b',q)for q in (2,4,12,17)]
def branchx():
 kk=keys+[bb[0]];u=[basevar[key]for key in kk];z,j=total(u,kk,Z)
 assert all(0 in a[0]for a in z.tolist())
 assert A('-1.681e-26')<j.det()<A('-1.680e-26')
 _,dh=gate(*full(u,kk,Z),[('f',9)])
 _,dm=vals(u+[Z],kk+[('f',9)],Z)
 slopes=j.solve(-M([[r[-1]]for r in dm.tolist()]+[[dh[0]]])).tolist()
 assert A('.08351')<slopes[-3][0]<A('.08353') and A('-.05202')<slopes[-2][0]<A('-.05200')
 print('base 33x33 Jacobian in (-1.681,-1.680)e-26; activated slopes in (.08351,.08353) and (-.05202,-.05200)')
 par=A('1e-8');u=isolate(total,kk,par,'1e-49');c,w,F=full(u,kk,par)
 ids14=[2,4,6,7,8,9,10,11,14,15,16,17,18,19]
 assert all(abs(w[i]*F[i]/100)>A('8.82e-13') for i in ids14)
 assert 0 in F[0] and 0 in F[5] # these are exact zeros of the pinned old inlet
 F[0]=F[5]=Z
 assert all(w[i]==Z or F[i]==Z for i in range(20)if i not in ids14)
 assert all(abs(c[i]-c[j])>A('.00309') for i in ids14 for j in ids14 if j<i)
 print('14 physical marked sites: min |bf| >8.82e-13; separation >.00309')
 return c,w,[t/100 for t in F]
