from priorprefix import *
def rem(p,b):
 r=list(p)
 while len(r)>=len(b):
  v=r[-1]/b[-1];k=len(r)-len(b)
  for i,x in enumerate(b):r[k+i]-=v*x
  r.pop()
 return r+[Z]*(len(b)-1-len(r))
def check_routes():
 g,rg=rule0();vs=g['vs'];p=g['pm'];p0=p[0];jp=pri([Z]+p);c=inter(vs,[pp(jp,z)/d for z,d in zip(vs,rg)]);nz(c[2]);nz(c[3]);v=c[2]/nz(c[3])-p[3];print('unmeasured fifth-rough gate forces sixth physical rough clock',v.str(14))
 for m in g['me']+[O]:
  md=[]
  for j,z in enumerate(vs):
   ca=hull(vs[:j]+vs[j+1:]);den=pp(pri(mul([Z,m,-O],ca)),m);md.append(-z*(m-z)/nz(den))
  def maps(e):
   R=[inter(vs,[s*z**i for s,z in zip(e,vs)])for i in range(2)];T=[add([q*ri[0]for q in p],ri,-p0)for ri in R];return R,T
  B0=inter(vs,md);b=[t/nz(B0[3])for t in B0];target=rem(pri([Z]+b),b);cols=[rem([Z]*i+p,b)for i in range(3)];mat=M([[q[j]for q in cols]for j in range(3)]);nz(mat.det());bet=mat.solve(M([[z]for z in target])).entries();three=nz(bet[2])
  R,T=maps(md);ih=[inter(vs,[pp(pri(t),z)/k for z,k in zip(vs,md)])for t in T];a,b=ih[1][3],-ih[0][3];nz(a);nz(b);hh=add([y*a for y in ih[0]],ih[1],b);four=nz(b*b*hh[0]-a*b*hh[1]+a*a*hh[2])
  e=[k/nz(z-v)for z,k in zip(vs,rg)];R,T=maps(e);meas=[inter(vs,[k*z**i/d for z,k,d in zip(vs,e,md)])[3]for i in range(2)];fr=[inter(vs,[pp(pri(t),z)/k for z,k in zip(vs,e)])[3]for t in T];five=nz(meas[0]*fr[1]-meas[1]*fr[0]);print('first measured',m.str(10),'three-rough coefficient',three.str(11),'four-rough homogeneous residual',four.str(11),'five-rough determinant',five.str(11))
 return locals()
if __name__=='__main__':check_routes()
