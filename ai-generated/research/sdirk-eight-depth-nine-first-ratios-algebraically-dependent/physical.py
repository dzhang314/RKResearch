import algebra as s
q=s.o
def c4test(K,g,u,v,a,d):
 one=K(1);zero=K(0);nzero=lambda x:not x.is_zero()
 E=q.pairs(g,u,a);O=q.pairs(g,v,d)
 def mat(w):return [[q.integral(x if w=='I'else q.N(x,g)if w=='N'else q.C(x),l)for x in E]for l in O]
 B,T,C=map(mat,'INC');W=T[0][0];assert nzero(W) and nzero(s.det(B));ro=T[0][1]/W;sig=T[1][0]/W
 true4=(C[1][0]-sig*C[0][0])/(B[1][0]-sig*B[0][0]);true5=(C[0][1]-ro*C[0][0])/(B[0][1]-ro*B[0][0])
 be=1+2*u-u**2;kk=4*u-be*(2-u);t=g*u;sd=3*u-2;ss=2*t*sd/kk;half=one/2;off=g*g*half
 ns=[[],[t],[2*t-ss,ss]];hh=[zero,t,2*t];nh=[zero,zero,ss*t]
 def lin(R,raw):
  M=[list(x)+[w]for x,w in zip(R,raw)];n=len(M);de=s.det(R);assert nzero(de)
  for i in range(n):
   j=next(j for j in range(i,n)if nzero(M[j][i]));M[i],M[j]=M[j],M[i];z=M[i][i];M[i]=[h/z for h in M[i]]
   for j in range(n):
    if j!=i:z=M[j][i];M[j]=[a-z*b for a,b in zip(M[j],M[i])]
  return [w[-1]for w in M]
 for j,clock in [(3,a),(4,true4)]:
  h=clock-g;ds=[off+g*x-x*x*half+y for x,y in zip(hh,nh)]
  R=[[one]*j,[2*x*x-y-h*x for x,y in zip(hh,nh)],[h*x-be*y for x,y in zip(hh,ds)]]
  rhs=[h,zero,-h*(off+g*h-h*h*half)]
  if j==4:
   V3=2*sd*(hh[-1]-t)*hh[-1]-2*kk*nh[-1];assert nzero(V3)
   R.append([2*kk*(clock-a)*x+(ro*V3 if i==3 else zero)for i,x in enumerate(hh)]);rhs.append(2*sd*(clock-a)*(h-t)*h)
  row=lin(R,rhs);assert nzero(row[-1]);ns.append(row);nh.append(sum((x*y for x,y in zip(hh,row)),zero));hh.append(h)
 cs=[x+g for x in hh];z=[one]*5;n=lambda w:[sum((a*b for a,b in zip(x,w)),zero)for x in ns];cc=lambda w:[a*b for a,b in zip(cs,w)];A=lambda w:[a+g*b for a,b in zip(n(w),w)]
 rr=lambda w:[a-b-c for a,b,c in zip(cc(A(w)),A(cc(w)),A(A(w)))];ds=[off+g*x-x*x*half+y for x,y in zip(hh,nh)]
 R=list(zip(*(rr(w)for w in [z,cs,cc(cs),n(n(z))])));sv=[d*d for d in ds];alpha=lin(R[:4],sv[:4]);r0=sum((w*a for w,a in zip(alpha,R[4])),zero)-sv[4]
 left=lin([list(e) for e in zip(*R[:4])],[-t for t in R[4]])+[one]
 enc=lambda x:list(map(int,x.to_list()))
 assert all(sum((a*b for a,b in zip(left,row)),zero).is_zero()for row in zip(*R))
 return dict(square=enc(r0),left=list(map(enc,left)),cols=[[enc(t)for t in row]for row in zip(*R)]+[list(map(enc,sv))],taps=[[enc(t)for t in row]for row in ns],c4=enc(true4),c5=enc(true5))
