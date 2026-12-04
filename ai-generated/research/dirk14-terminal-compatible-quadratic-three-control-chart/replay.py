from tableau import *
from moving_derivatives import calc,anchor

@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def gen(total,low,t0):
  if not total:yield ();return
  for j in range(low,total+1):
   for t in trees(j):
    if j==low and t<t0:continue
    for rest in gen(total-j,j,t):yield(t,)+rest
 return list(gen(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(den(q)for q in t)
def profiles(A):
 @lru_cache(None)
 def ap(t):return [dot(row,val(t))for row in A]
 @lru_cache(None)
 def val(t):
  if not t:return [O]*20
  return [prod(vals,start=O)for vals in zip(*(ap(u)for u in t))]
 return val

def close(v,b='1e-20'):assert 0 in v and abs(v)<A(b),v
obs,(c,w,f,r,AA,d3,rA,B15,ell,rY,pat,U)=doit(tuple(range(8)))
def audit():
 for coeff in (D-tt).coeffs():close(coeff,'1e-40')
 v,j=calc(anchor);js=j.tolist()
 for z in v.tolist()[:29]:close(z[0],'1e-17')
 for x,y in zip(v.tolist()[-3:],obs):close(x[0]-y,'1e-19')
 l=M([row[:29]for row in js[:29]]);u=M([row[29:]for row in js[:29]]);lo=M([row[:29]for row in js[29:]]);hi=M([row[29:]for row in js[29:]])
 sc=hi-lo*l.solve(u)
 assert A('-3.828e-21')<l.det()<A('-3.827e-21') and A('-9.552e10')<sc.det()<A('-9.551e10')
 print('29x29 constrained geometry determinant in (-3.828,-3.827)e-21; implicit 3x3 true-control determinant in (-9.552,-9.551)e10')
 for n,low,high in ((9,'1.717e-50','1.718e-50'),(10,'-1.607e-56','-1.606e-56'),(11,'-1.033e-65','-1.032e-65')):
  cols=[[t**j for t in c]for j in range(n)]+[h,[v*v for v in h]]+[[z*t**j for z,t in zip(f,c)]for j in range(n-4)]
  if n==9:cols.append([t*z for t,z in zip(c,B15[-1])])
  d=M([v[:len(cols)]for v in cols]).det();assert A(low)<d<A(high)
 assert all(abs(r[i])>A('4.118e-9')for i in range(9,19)) and abs(ell[-1])>A('2.97e-5')
 ids=[i for i in range(20)if i not in(1,3)]
 marks=[i for i in ids if abs(f[i])>0];assert len(marks)==14
 assert all(abs(w[i])>A('.000938')for i in ids)
 assert all(abs(w[i]*f[i])>A('1.331e-7')for i in marks)
 assert all(abs(c[i]-c[j])>A('.007632')for j in marks for i in marks if i!=j)
 print('independent true-column counts 17, 18, 20; fourteen separated marked abscissae and eighteen nonzero individual weights')
 from pilot_rows import verify
 kp,zp,fp=g.g.k,g.g.rthird,g.f[8];d=A('.00001')
 for j,(k,z,q)in enumerate([(kp,zp,fp),(kp+d/10,zp,fp),(kp,zp+d,fp),(kp,zp,fp+d/10)]):verify(k,z,q,not j)
 print('three distinct true old pilot perturbations: all 85 original profiles and physical interpolation pivots checked')
 for row in AA:assert all(x.is_finite()for x in row)
 for i,row in enumerate(AA):
  assert all(x==Z for x in row[i+1:])
  close(sum(row,Z)-c[i]);close(dot(row,[t*t for t in c])-c[i]**3/3-h[i]);close(dot(row,h)-f[i])
 V=profiles(AA);nt=0
 for n in range(1,13):
  for t in trees(n):
   q=V(t);close(dot(w,q)-O/den(t),'7e-36');nt+=1
   if n<=8:
    for j in range(14-n):close(dot(w,[x**j*z for x,z in zip(c,q)])-O*n/(den(t)*(n+j)))
    for j in range(10-n):close(dot(ell,[x**j*z for x,z in zip(c,q)]))
    for j in range(3):close(dot(r,[x**j*z for x,z in zip(c,q)]))
 assert nt==7813
 t=(((),(),()),((((),(),(),(),()),),));assert size(t)==13
 q=dot(w,V(t))-O/den(t);assert A('-3.633e-6')<q<A('-3.632e-6')
 star=dot(w,[t**13 for t in c])-O/14;assert A('1.6258e-10')<star<A('1.6259e-10')
 print('7813 original order-12 weights, all original paid eighth moments, separated order-13 tree in (-3.633,-3.632)e-6; degree-13 scalar moment fails in (1.6258,1.6259)e-10')
if __name__=='__main__':audit()
