from tworeal import *
from predecessor import adj,tr,sz,fact
from functools import lru_cache
from math import prod
def original(h,nn):
 c,b,a=[h[q]for q in ('c','b','a')];n=len(c)
 @lru_cache(None)
 def v(t):
  qq=[O]*n
  for u in t:qq=[x*y for x,y in zip(qq,av(u))]
  return qq
 @lru_cache(None)
 def av(t):return [dot(rr,v(t))for rr in a]
 er=Z;nr=0;bad=[];ids=[]
 for p in range(1,nn+2):
  e0=[dot(b,v(t))-O/fact(t)for t in tr(p)]
  if p<=nn:check(e0,'1e-37');nr+=len(e0);er=max(er,max(abs(z).upper()for z in e0))
  else:bad=[(t,e)for t,e in zip(tr(p),e0)if 0 not in e]
 print('actual original trees',nn,nr,er.str(9),'next separated',len(bad),str(bad[0][0])if bad else '',bad[0][1].str(12)if bad else '')
def table(repair=True):
 h0=polar();g=h0['g'];p=g['ppc'];l=h0['l'];zv=g['vir'];ms=g['mes'];W=g['cw'];tau=h0['tau'];pc=h0['p0'];old=[l*t for t in h0['rr']+[h0['t9']]];oldh=P(hull(old));sg=[w*oldh(v)for w,v in zip(W[5:],zv)];extra=[]
 for j in range(3):
  if (sg[j]>0)!=(sg[j+1]>0):extra.append((3*zv[j]+2*zv[j+1])/5)
 for j in range(4-len(extra)):extra.append(A('-.12')-A('.17')*j)
 oh=P(hull(old+extra));Q=P([-tau,O/l]);co=P(inter(zv,[-Q(x)**2/nz(w*p.derivative()(x)*oh(x))for x,w in zip(zv,W[5:])]))
 fresh=[rt(co,zv[j],zv[j+1],550)for j in range(3)];rr=old+extra+fresh;assert len(rr)==13
 G=P(hull(rr));kap=O/nz(co[3]);nx=lambda x:x/l;mk=lambda x:(x,kap*Q(x)**2/nz(p(x)*G.derivative()(x)),p(x),Z);me=lambda i:(ms[i],W[i],Z,Z);rs=h0['r'],h0['ss'];hd=[(l*t,Z,F,h)for t,F,h in zip(rs,h0['fh'],h0['hh'])];stage=[me(0),*hd,*map(mk,old),me(1),me(2),me(3),*map(mk,extra+fresh),me(4)];c,b,f,hh=map(list,zip(*stage));gg=[u/nz(Q(t))for u,t in zip(f,c)];y=[1-q for q in c];xn=[nx(k)for k in c];s,targ=map(list,zip(*[h0['block'](x,F,H,Gf)for x,F,H,Gf in zip(xn,f,hh,gg)]))
 for j,hhp in enumerate(h0['hidden']):
  for i in range(20):targ[i][j]+=hh[i]*pp(hhp,xn[i])
 S=list(map(list,zip(*s)));tar=list(map(list,zip(*targ)));N=M([v[:10]for v in S]);nz(N.det());a=[rr+[Z]*(20-len(rr)) for rr in h0['rows']]
 for i in range(10,20):a.append(N.solve(M([[v[i]]for v in tar])).entries()+[Z]*10)
 a=[[v*l for v in row]for row in a];L,T=adj(c,b,gg,7)
 def lA(q):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[z-y for z,y in zip(t,lA(q))]for q,t in zip(L,T)];check([dot(v,r)for r in res for v in S],'1e-66');M7=M([q[-7:]for q in L]);nz(M7.det());out=M7.solve(M(res)).tolist();check([v for i,r in enumerate(out,13)for j,v in enumerate(r)if j>i],'1e-66')
 for i,row in enumerate(out,13):
  for j,v in enumerate(row):
   if j<=i:a[i][j]+=v
 for i,row in enumerate(a):check([dot(row,v)-l*tar[k][i]for k,v in enumerate(S)],'1e-61');assert all(v.is_zero()for v in row[i+1:])
 for q,t in zip(L,T):check([v-u for v,u in zip(lA(q),t)],'1e-60')
 for k in range(14):check([dot(b,[t**k for t in c])-O/(k+1)],'1e-76')
 gn=lambda q:[B*v*t**q for B,v,t in zip(b,gg,c)]
 zeroes=[[B*t**k for B,t in zip(b,c)]for k in range(8)]+[gn(k)for k in range(5)]+[[B*v*F for B,v,F in zip(b,gg,f)]]
 check([dot(q,[z*t**j for z,t in zip(gg,c)])for j in range(4)for q in zeroes],'1e-89')
 # Both required fourth-direction squares and their first clocked counterparts.
 check([dot(b,[v*v*t**j for v,t in zip(gg,c)])for j in range(8)],'1e-90')
 print('13 rough + 5 measured + 2 hidden, complete seven actual adjoints, g coefficient', (T[2][3]/b[3]-y[3]**3/3).str(7))
 if repair:
  q=[B*v*z*z for B,v,z in zip(b,gg,y)];V=S+[[z**6 for z in xn],[F*z*z for z,F in zip(xn,f)],gg];N1=M([v[:13]for v in V]);N2=M([v[-8:]for v in L+[q]]);nz(N1.det());nz(N2.det());rr0=lA(q);check([dot(rr0,v)for v in S],'1e-60');w=N1.solve(M([[Z]]*10+[[-dot(rr0,v)]for v in V[10:]])).entries();u=N2.solve(M([[Z]]*7+[[O]])).entries()
  for i,uu in enumerate(u,12):
   for j,ww in enumerate(w):a[i][j]+=uu*ww
  r=lA(q);check([dot(r,v)for v in V],'1e-53');print('extra projection, donor and reverse determinants',N1.det().str(10),N2.det().str(10))
  for i,row in enumerate(a):check([dot(row,v)-l*tar[k][i]for k,v in enumerate(S)],'1e-52');assert all(v.is_zero()for v in row[i+1:])
  for q,t in zip(L,T):check([w-v for w,v in zip(lA(q),t)],'1e-52')
 return locals()
if __name__=='__main__':h=table();original(h,12)
