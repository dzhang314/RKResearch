from inlet13 import *
from math import prod
from functools import lru_cache
def realroot(f,s,eps='1e-5'):
 t=A(s);ep=A(eps);return rt(f,t-ep,t+ep)
def tail5(pm,tau,vs):
 X=P([0,1]);th=A('.97');mu=[O]
 for j in range(1,7):mu.append(mu[-1]*j/(th+j))
 sig=[1-z for z in vs];S4=[prod((X-q for j,q in enumerate(sig)if i!=j),start=P([O]))for i in range(5)];co=[y*(z-tau)**2/nz(v(y))for z,y,v in zip(vs,sig,S4)];R=[P([q[k]*mu[k+1]for k in range(5)])for q in S4]
 def form(d):
  return sum((q*(w/nz(v(d)))for q,w,v in zip(S4,co,R)),P([]))
 d=realroot(lambda k:form(k)(k),'.60959472','.0003');h=form(d)
 # H is normalized in physical reverse distance; convert the three non-unit nodes back to normalized y.
 h3,rem=mod(h.coeffs(),[-d,O]);check(rem,'1e-90');pp3=P(h3)(d*X);ys=[realroot(pp3,x,'.002')for x in ('.074143','.589705','1.78624')]+[O];pb=pm(1-d*X);K=P([sum((pb[k]*mu[k-j]for k in range(j+1,6)),Z)for j in range(5)])
 def mat(w):
  n=[Z,-K(w)/nz(pb(w))]
  for j in range(1,5):n.append(w*n[-1]+mu[j])
  return M([[n[j],mu[j],mu[j+1],n[j+1]/(j+1)]for j in range(1,5)])
 w=realroot(lambda v:mat(v).det(),'.058807134','.00003');check([mat(w).det()],'1e-87');ys.append(w);tail=[1-d*t for t in ys];print('regulated five-site reverse geometry',d.str(14),*[q.str(13)for q in ys]);return tail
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
def actual(nadj=7):
 h0=inlet();p,d=h0['p'],h0['d'];X=P([Z,O]);l=p['l'];u=p['u'];pm=P(d['pc']);tau=d['tau'];rootbs=[('.053','.061'),('.198','.206'),('.51','.54'),('.695','.733'),('.948','.977')];vs=[rt(pm,a,b)for a,b in rootbs];nm=d['me'];W=[pp(d['HH'],q)/nz(pp([(j+1)*d['T'][j+1]for j in range(len(d['T'])-1)],q))for q in nm+vs];vv=h0['v'];lc=P(d['lc']);corr=P(d['corr'])
 def nvalue(t):return (lc(t)-pm(t)*corr(t))/nz(t-tau)
 r8=rt(h0['D8'],'.84950','.84965');nz(h0['E'][0](r8));old=list(d['rr'])+[l*r8];B5=prod((X-z for z in old),start=P([O]));extra=tail5(pm,tau,vs)
 B10=old+extra;BB=prod((X-t for t in B10),start=P([O]));qq=(X-tau)**2;Cc4=P(inter(vs,[-qq(z)**2/nz(ww*pm.derivative()(z)*BB(z))for z,ww in zip(vs,W[5:])]))
 fresh=[realroot(Cc4,ss,'.01')for ss in ('.0559485757','.1588141271','.2227024116','1.21317284')];rr=B10+fresh;GG=prod((X-t for t in rr),start=P([O]));kap=1/nz(Cc4[4]);fg=lambda t:pm(t)/nz(t-tau);rg=lambda t:pm(t)/nz(qq(t));marked=lambda t:(t,kap*qq(t)**2/nz(pm(t)*GG.derivative()(t)),fg(t),rg(t),Z,nvalue(t));measured=lambda j:(nm[j],W[j],Z,Z,Z,(nm[j]/nz(pp(d['HH'],nm[j]))if j else Z));f1=h0['f0']['f'][1];hh=h0['f0']['hf'][1];hid=(l*u,Z,f1,f1/nz(l*u-tau),hh,Z)
 for i,t in enumerate(rr):
  nz(t-tau);nz(pm(t))
  for v in rr[:i]:nz(v-t)
 for t0 in nm:
  for r0 in rr:nz(r0-t0)
 stage=[measured(0),hid,*map(marked,old[:4]),measured(1),marked(old[4]),marked(fresh[0]),measured(2),measured(3),*map(marked,fresh[1:]+list(reversed(extra))),measured(4)]
 c,b,f,g,h,v=map(list,zip(*stage));cx=[z/l for z in c];S,tg=h0['io'](cx,f,h,v);pre=[row+[Z]*13 for row in h0['pre']];M8=M([r[:8]for r in S[:8]]);nz(M8.det());pre.append(M8.solve(M([[w[7]]for w in tg[:8]])).entries()+[Z]*12);M9=M([row[:9]for row in S]);nz(M9.det())
 for i in range(8,20):pre.append(M9.solve(M([[w[i]]for w in tg])).entries()+[Z]*11)
 for i,ri in enumerate(pre):check([dot(ri,v0)-target[i]for v0,target in zip(S,tg)],'1e-85')
 a=[[l*x for x in row]for row in pre];L,T=regadj(c,b,g,nadj);base=20-nadj
 def lA(q,a):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[z-y for z,y in zip(t,lA(q,a))]for q,t in zip(L,T)];check([dot(v0,rr0)for v0 in S for rr0 in res],'1e-78');hm=M([q[base:]for q in L]);nz(hm.det());add0=hm.solve(M(res)).tolist();check([z for i,row in enumerate(add0,base)for j,z in enumerate(row)if j>i],'1e-72')
 for i,row in enumerate(add0,base):
  for j,v0 in enumerate(row):
   if j<=i:a[i][j]+=v0
 for i,row in enumerate(a):
  check([dot(row,v0)-l*q[i]for v0,q in zip(S,tg)],'1e-62');assert all(x.is_zero()for x in row[i+1:])
 for row,target in zip(L,T):check([z-y for z,y in zip(lA(row,a),target)],'1e-63')
 print('physical',len(c),'measured in slot 7',c[6].str(12),'true fourth vector',v[6].str(12),'new eighth physical',c[7].str(12),'candidate self tap',a[7][7].str(10),'available donor ranks',M8.det().str(8),M9.det().str(8),'adjoints',nadj,hm.det().str(8),'forward zero-model moments checked')
 rows=[[B*t**j for B,t in zip(b,c)]for j in range(8)]+[[B*gg*t**j for B,gg,t in zip(b,g,c)]for j in range(5)]+[[B*gg*ff for B,gg,ff in zip(b,g,f)]];check([dot(q,v)for q in rows],'1e-75');check([dot(q,[ff*t**j for ff,t in zip(f,c)])for j in range(3)for q in rows],'1e-75')
 return locals()
def full():
 H=actual(7);c,b,g,f,v,a=map(H.get,('c','b','g','f','v','a'));L=H['L'];S=H['S'];cx=H['cx'];y=[1-z for z in c];rw=[[B*t**5 for B,t in zip(b,y)],[B*gg*t*t for B,gg,t in zip(b,g,y)]];tar=[[B*t**6/6 for B,t in zip(b,y)],[Z]*20];extra=[[t**6 for t in cx],[ff*t*t for ff,t in zip(f,cx)],v];V7=S+extra;gram=M([z[:12]for z in V7]);right=M([t[-9:]for t in L+rw]);nz(gram.det());nz(right.det())
 def lA(q):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[o-t for o,t in zip(lA(q),targ)]for q,targ in zip(rw,tar)];check([dot(r,s)for r in res for s in S],'1e-60');W=gram.solve(M([[Z,Z]]*9+[[-dot(s,r)for r in res]for s in extra])).transpose();U=right.solve(M([[Z,Z]]*7+[[O,Z],[Z,O]]));K=U*W
 for i in range(9):
  for j in range(12):a[11+i][j]+=K[i,j]
 for lrow,krow in zip(L,H['T']):check([w-z for w,z in zip(lA(lrow),krow)],'1e-52')
 for r,t in zip(rw,tar):check([dot(p,[w-z for w,z in zip(lA(r),t)])for p in V7],'1e-52')
 for i,r in enumerate(a):check([dot(r,w)-H['l']*z[i]for w,z in zip(S,H['tg'])],'1e-52');assert all(t.is_zero()for t in r[i+1:])
 print('two projected identities and signed square',gram.det().str(11),right.det().str(11),dot(b,[t*t for t in v]).str(7));return H
