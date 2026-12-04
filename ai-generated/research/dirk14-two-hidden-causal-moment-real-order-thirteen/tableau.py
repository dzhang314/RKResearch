from fourgeo import *
from tworeal import rt,nz,check
from twotable import original
from itertools import permutations
from predecessor import tr,sz,fact
from pathlib import Path
def polycomp(p,q):
 s=[]
 for a in reversed(p):s=add(mul(s,q),[a])
 return s
def determinant(a):
 import itertools
 n=len(a);v=a[0][0]*0
 for ix in permutations(range(n)):
  s=(-1)**sum(ix[i]>ix[j]for i in range(n)for j in range(i+1,n));t=a[0][0]*0+1
  for i,j in enumerate(ix):t=t*a[i][j]
  v=v+s*t
 return v
def tailinputs(front):
 p=P(front['p']);m=P(front['m']);vir=[rt(p,a,b,650)for a,b in [('.064','.067'),('.209','.212'),('.504','.511'),('.564','.576')]];meas=[Z]+[rt(m,a,b,650)for a,b in [('.42','.44'),('.785','.8'),('.923','.945')]]+[O];D=P(hull(meas+vir));hh=[sum((D[k]/(k-i)for k in range(i+1,len(D))),Z)for i in range(len(D)-1)];W=[pp(hh,z)/nz(D.derivative()(z))for z in meas+vir];B6=P(hull(front['cc']));l=front['l'];tau=front['tau'];qv=[x/l-tau for x in vir];den=[w*p.derivative()(x)**2*B6(x)for w,x in zip(W[5:],vir)];[nz(v)for v in den];nz(p[4]);nz(p(l*tau));return locals()
def given3(h,theta,d,w,ret=False):
 C=type(theta);o=C(1);z=C(0);mu=[o]
 for j in range(1,7):mu.append(j*mu[-1]/(theta+j))
 pb=polycomp(h['p'].coeffs(),[o,-d]);k=[sum((pb[j]*mu[j-i]for j in range(i+1,5)),z)for i in range(4)];vs=[(1-x)/d for x in h['vir']];r0=dot(pb,mu[1:6]);r1=sum((y*pp(k,v)/(v*k0*(v-w))for y,v,k0 in zip(h['qv'],vs,h['den'])),z);n=[z,-pp(k,w)/pp(pb,w)]
 for j in range(1,5):n.append(w*n[-1]+mu[j])
 r2=determinant([[n[j],mu[j],mu[j+1],n[j+1]/(j+1)]for j in range(1,5)]);return locals()if ret else[r0,r1,r2]
def suffix(f):
 th0=tailinputs(f);ff=lambda a,b,c:given3(th0,a,b,c);box3,jdet,rr,off=contraction(ff,['-.6224758437441408','.9074678616511019','.8562156254408629'],3,radius='1e-124');h=given3(th0,*box3,True);th,d,w=box3;H0=P(inter(h['vs'],[-v*q/nz(pp(h['k'],v))for v,q in zip(h['vs'],th0['qv'])]));pb=P(h['pb']);H=H0-pb*(H0(O)/nz(pb(O)));nz(H[4]);q,rem=__import__('twoliteral').mod(H.coeffs(),[-O,O]);check(rem,'1e-54');cubic=P(q);us=[rt(cubic,a,b,490)for a,b in [('-.84','-.74'),('.40','.46'),('.91','.96')]]+[O];mr=lambda u:th0['p'](1-d*u)/nz((1-d*u)/f['l']-f['tau']);h4=P(hull(us));g0=[mr(u)for u in us];vt=[sum((u**j/(g*h4.derivative()(u))for g,u in zip(g0,us)),Z)for j in range(1,6)];nz(vt[0]);check([v-vt[0]*h['mu'][j]/h['mu'][1]for j,v in enumerate(vt,1)],'1e-53');tail=[1-d*u for u in us+[w]];base=f['cc']+tail;b11=P(hull(base));p=th0['p'];vals=[-q*q/nz(W*p.derivative()(x)*b11(x))for q,W,x in zip(th0['qv'],th0['W'][5:],th0['vir'])];pc=P(inter(th0['vir'][:3],vals[:3]));nz(pc[2]);check([pc(th0['vir'][3])-vals[3]],'1e-51');fresh=[rt(pc,a,b,490)for a,b in [('.501','.505'),('.571','.576')]];print('real regular tail and support',*[v.str(12)for v in box3],jdet.str(8),'two remaining roughs',*[v.str(12)for v in fresh]);return locals()
def regadj(c,b,g,LN):
 assert LN==7;y=[1-t for t in c];ri=list(range(18,12,-1));ys=[y[i]for i in ri];gs=[g[i]for i in ri];seq=[(1,0),(2,0),(3,0),(0,1),(4,0),(1,1)];cols=[[t**k*z**m for t,z in zip(ys,gs)]for k,m in seq];deg=[-1,0,1,1,2,2];hk={0:P([])};rs=[]
 def base(j,t):k,m=seq[j];return Z if m else t**(k+1)/(k+1)
 for i in range(1,7):
  for j in range(1,6):
   n=deg[j]+1
   if j not in hk and len(rs)==n:hk[j]=P(inter(ys[:n],[(dot(q,cols[j])-base(j,ys[k]))/nz(gs[k])for k,q in enumerate(rs)])if n>1 else[(dot(rs[0],cols[j])-base(j,ys[0]))/nz(gs[0])])
  H=M([v[:i]for v in cols[:i]]);nz(H.det());rs.append(H.solve(M([[base(j,ys[i-1])+gs[i-1]*hk[j](ys[i-1])]for j in range(i)])).entries())
 for i,q in enumerate(rs):check([dot(q,cols[j])-base(j,ys[i])-gs[i]*hk[j](ys[i])for j in range(6)],'1e-66')
 L=[b]+[[B*t**k*v**m for B,t,v in zip(b,y,g)]for k,m in seq];T=[[B*t for B,t in zip(b,y)]]+[[B*(base(j,t)+v*hk[j](t))for B,t,v in zip(b,y,g)]for j in range(6)];return L,T

def run():
 f=get4();h=suffix(f);g0=h['th0'];rr=f['cc']+h['fresh']+h['tail'];kap=O/nz(h['pc'][2]);G=P(hull(rr));pc=P(f['p']);l=f['l'];tau=f['tau'];Q=lambda x:x/l-tau
 for i,v in enumerate(rr):
  nz(Q(v));nz(pc(v))
  for w in rr[:i]:nz(v-w)
 mk=lambda x:(x,kap*Q(x)**2/nz(pc(x)*G.derivative()(x)),pc(x),Z);me=lambda i:(g0['meas'][i],g0['W'][i],Z,Z);d=f['d'];s0,l0=d['r'],d['s'];hd=[(l*t,Z,v,hh)for t,v,hh in zip([s0,l0],d['fh'],d['hh'])];stage=[me(0),*hd,*map(mk,f['cc']),me(1),me(2),me(3),*map(mk,h['fresh']+list(reversed(h['tail']))),me(4)];c,b,ff,hh=map(list,zip(*stage));gg=[u/nz(Q(t))for u,t in zip(ff,c)];x=[v/l for v in c];yy=[1-z for z in c];k,GH,B,L=d['k'],d['GH'],d['B'],d['L'];U,V=f['u3'],f['v3'];ys=[]
 for t,F,H,Gf in zip(x,ff,hh,gg):ys.append(([O,t,t*t,t**3,t**4,H,t*H,F,t**5,t*F],[t,t*t/2,t**3/3+H,t**4/4+k*F,t**5/5+pp(B,t)*F,F,pp(GH,t)*F,pp(L,t)*F,t**6/6+Gf*pp(U,t),Gf*pp(V,t)]))
 S0,T0=map(list,zip(*ys));w5=d['inputs'](d['ts'],d['fs'],f['t'],f['tf'],True,d['U'],f['sl']['w'])[4];a=[[Z],[s0/2,s0/2],[l0/2,Z,l0/2]]+d['rs']+[w5]
 for j in range(10):
  a1,a2=[(dot(a[i],[row[j]for row in S0[:i+1]])-T0[i][j])/hh[i]for i in (1,2)];aa=(a2-a1)/(l0-s0)
  for i in range(20):T0[i][j]+=hh[i]*(a1+aa*(x[i]-s0))
 S=list(map(list,zip(*S0)));tar=list(map(list,zip(*T0)));N9=M([v[:9]for v in S[:9]]);nz(N9.det());w9=N9.solve(M([[v[8]]for v in tar[:9]])).entries();a.append(w9);N10=M([v[:10]for v in S]);nz(N10.det())
 for i in range(9,20):a.append(N10.solve(M([[v[i]]for v in tar])).entries())
 a=[[v*l for v in r]+[Z]*(20-len(r))for r in a]
 L,T=regadj(c,b,gg,7)
 def La(q):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[v-u for v,u in zip(t,La(q))]for q,t in zip(L,T)];check([dot(v,r)for v in S for r in res],'1e-46');LM=M([q[-7:]for q in L]);nz(LM.det());corr=LM.solve(M(res)).tolist()
 for i,row in enumerate(corr,13):
  for j,z in enumerate(row):
   if j<=i:a[i][j]+=z
   else:check([z],'1e-43')
 rw=[[B*y**5 for B,y in zip(b,yy)],[B*gf*y*y for B,gf,y in zip(b,gg,yy)]];tv=[[B*y**6/6 for B,y in zip(b,yy)],[Z]*20];VS=S+[[t**6 for t in x],[u*t*t for t,u in zip(x,ff)],gg];M13=M([u[:13]for u in VS]);nl=M([v[-9:]for v in L+rw]);nz(M13.det());nz(nl.det());dif=[[v-o for v,o in zip(La(q),tt)]for q,tt in zip(rw,tv)];check([dot(r,v)for r in dif for v in S],'1e-46')
 W=M13.solve(M([[Z,Z]]*10+[[-dot(r,v)for r in dif]for v in VS[10:]])).transpose();mU=nl.solve(M([[Z,Z]]*7+[[O,Z],[Z,O]]));K=mU*W;illegal=K[0,12];check([illegal],'1e-38')
 for i in range(9):
  for j in range(13):
   if (i,j)!=(0,12):a[i+11][j]+=K[i,j]
 for i,row in enumerate(a):assert all(v.is_zero()for v in row[i+1:]);check([dot(row,col)-l*tar[j][i]for j,col in enumerate(S)],'1e-38')
 for q,t in zip(L,T):check([v-u for v,u in zip(La(q),t)],'1e-40')
 for q,t in zip(rw,tv):check([dot(v,[u-z for u,z in zip(La(q),t)])for v in VS],'1e-39')
 print('causal repair: sole forbidden entry',illegal.str(8),'full forward and reverse minors',M13.det().str(10),nl.det().str(10));return locals()
if __name__=='__main__':h=run();original(h,13)
