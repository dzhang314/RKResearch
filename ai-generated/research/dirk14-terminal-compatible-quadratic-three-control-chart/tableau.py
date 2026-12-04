from certificate import *
from itertools import permutations
from functools import lru_cache
from math import prod
x1,x2,z1,z2,k,lamb=box2[:6];ls=box2[6:10];a0,a1,de,th=box2[10:14];rt2=box2[14:20];tri=box2[20:23]
tt=T0+th*T7;tl=tt*k;Sl=k*(S1+th*Sd)-p
L=P(ls);F=p*L+R*((a0+a1*X)*(X-1)+de*L(O));G=F**2+Sl*L*F-tl*L**2
roots=[Z]+rt2[:5]+[s,rt2[5]];Hf=H_0+th*H_1;newMid=[near(G,q,.0000003,196)for q in (.52699243,.79516755,.81146377)]
MM=g.hull([Z,s,rt2[0],rt2[3]]);T4=divmod(tt,MM)[0]
D=D8+th*Dd;VV=V8+th*Vd
# Invariant old coordinates, followed by the two fixed new stages,
# five free new stages, three prescribed terminal clocks, and the endpoint.
def rough(z,fval=None):
 u=F(z)/nz(L(z))if fval is None else fval
 return (z,k*L(z)**2/nz(F(z)*G.derivative()(z)),u)
def measured(z):return (z,(Hf(z)+O/nz(F(z)))/nz(tt.derivative()(z)),Z)
rr5=[rough(t)for t in g.xr];md0,mds=measured(Z),measured(s)
orig=[md0,(g.c[1],Z,g.f[1]),rr5[0],(g.c[3],Z,g.f[3]),rr5[1],mds,rr5[2],rr5[3],rr5[4],rough(x1,z1),rough(x2,z2)]
pool=[measured(rt2[0]),measured(rt2[3])]+[rough(z)for z in newMid+list(tri)]
last=rough(O);h=g.h
S0=[X**i for i in range(6)]+[P([])]*3
def doit(perm,verbose=True):
 c,w,f=map(list,zip(*(orig+[pool[j]for j in perm]+[last])))
 V=[[x**j for j in range(6)]+[hh,ff,x*ff]for x,hh,ff in zip(c,h,f)];io=M(V[:9]).inv()
 def fit(j):
  z=[(dot(g.Ao[i],[v[j]for v in V])-S0[j].integral()(c[i]))/nz(f[i])for i in g.ids]
  return P(sole(g.vand(g.xr[:3],3),z[:3]))
 rh=[fit(i)for i in range(9)]
 UL=M([[p.integral()(x)+ff*v(x)for p,v in zip(S0,rh)]for x,ff in zip(c[9:],f[9:])])
 E=[[p(x)+ff*q(x)for p,q in zip(ps,qs)]for x,ff in zip(c[9:],f[9:])]
 target=[[a(x)+ff*b(x)+lamb*j*(D(x)+ff*VV(x))for x,ff in zip(c[9:],f[9:])]for a,b,j in zip(UA,UB,bg)]
 TW=[[Z]*11 for _ in range(11)]
 for i in range(9):
  n=min(i+1,3);TW[i][:n]=sole(M([e[:n]for e in E[:n]]).transpose(),[v[i]for v in target[:n]])
 for j in range(10):
  y=1-c[9+j];TW[9][j]=(w[9+j]*y**2/2-sum((w[9+i]*(1-c[9+i])*TW[i][j]for i in range(9)),Z))/nz(w[18]*(1-c[18]))
  TW[10][j]=(w[9+j]*y-sum((w[9+i]*TW[i][j]for i in range(10)),Z))/nz(w[19])
 old=((UL-M(TW)*M(V[9:]))*io).tolist();tab=[v+[Z]*(20-len(v))for v in g.Ao]+[a+b for a,b in zip(old,TW)]
 for i in range(11):
  for j in range(3):assert 0 in dot(TW[i],[v[j]for v in E])-target[j][i]
 B15=[[t**j for t in c]for j in range(8)]+[h,[z*z for z in h]]+[[u*t**j for u,t in zip(f,c)]for j in range(4)]+[[Z]*9+target[0]]
 b15=M([v[:15]for v in B15]);nz(b15.det())
 Y=[1-x for x in c];ell=[bb*ff for bb,ff in zip(w,f)]
 def adj(j,tab):return [sum((w[i]*Y[i]**j*tab[i][k]for i in range(20)),Z)-w[k]*Y[k]**(j+1)/(j+1)for k in range(20)]
 def pre(v,tab):return [sum((v[i]*tab[i][j]for i in range(20)),Z)for j in range(20)]
 row=[bb*(T4(x)-T4(O)*ff/f[-1])for bb,x,ff in zip(w,c,f)]
 for i in [0,5]+[ii for ii in range(11,19)if perm[ii-11]<2]:
  q=divmod(MM,X-c[i])[0]*(O/nz(MM.derivative()(c[i])))
  row[i]-=g.I(T4*q)
 fac=w[18]*Y[18]**3/nz(6*row[18]);r=[v*fac for v in row];rY=[v*z for v,z in zip(r,Y)]
 M3=M([[w[i]*Y[i]**j for i in range(17,20)]for j in range(3)]);u=sole(M3,[0,0,1]);dif=[a-b for a,b in zip(r,adj(2,tab))]
 for z in dif[-2:]:assert 0 in z
 A1=[q.copy()for q in tab]
 for i in range(17,20):
  for j in range(18):A1[i][j]+=u[i-17]*dif[j]
 rAm=pre(r,A1);d3m=adj(3,A1)
 # Determine both affine multiples from the final two nonterminal columns.
 R2=M([[r[i],rY[i]]for i in (17,18)])
 def fitr(v):
  u=sole(R2,[v[17],v[18]]);return [u[0]*z+u[1]*t for z,t in zip(r,rY)],u
 d3,ps3=fitr(d3m);rA,psA=fitr(rAm);dr=[a-b for a,b in zip(d3,d3m)];dv=[a-b for a,b in zip(rA,rAm)]
 for z in dr[-3:]+dv[-3:]:assert 0 in z
 mm=M([[w[i]*Y[i]**j for i in range(15,20)]for j in range(4)]+[r[15:]])
 zv=[sole(mm,[0,0,0,int(k==0),int(k==1)])for k in range(2)]
 extra=zv[0][0]*dr[16]+zv[1][0]*dv[16];assert 0 in extra
 AA=[a.copy()for a in A1]
 for i in range(15,20):
  for j in range(min(i+1,17)):AA[i][j]+=zv[0][i-15]*dr[j]+zv[1][i-15]*dv[j]
 for v0,w0 in [(adj(2,AA),r),(adj(3,AA),d3),(pre(r,AA),rA)]:
  for x,y in zip(v0,w0):assert 0 in x-y
 # Final three outputs still necessary on V8: D4, ell*A, (rY)*A.
 left=[adj(4,AA),pre(ell,AA),pre(rY,AA)]
 corr=[sole(b15,[-dot(z,v)for v in B15])for z in left]
 pat=M([[w[i]*Y[i]**j for i in range(12,20)]for j in (0,1,2,3)]+[r[12:]]+[[w[i]*Y[i]**4 for i in range(12,20)],ell[12:],rY[12:]])
 inv=pat.inv();U=(M(inv.tolist())*M([[Z]*15 for j in range(5)]+corr)).tolist()
 obs=[U[0][13],U[0][14],U[1][14]]
 if verbose:
  assert A('-4.930e-41')<b15.det()<A('-4.929e-41') and A('-1.039e-30')<pat.det()<A('-1.038e-30')
  assert A('-.05844')<obs[0]<A('-.05842') and A('6.3183')<obs[1]<A('6.3185') and A('-44.416')<obs[2]<A('-44.414')
  print('actual rank-15 tableau; fourth-from-last compatibility holds, five complete adjoint rows')
  print('three remaining obstructions in (-.05844,-.05842), (6.3183,6.3185), (-44.416,-44.414)')
 return obs,(c,w,f,r,AA,ps3,psA,B15,ell,rY,pat,U)
