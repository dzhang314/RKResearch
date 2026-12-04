from qnext import *
from predecessor import rt,adj
from functools import lru_cache
def actual(nadj=7):
 h0=inlet();p,d=h0['p'],h0['d'];X=P([Z,O]);l=p['l'];u=p['u'];pm=P(d['pc']);tau=d['tau'];rootbs=[('.053','.061'),('.198','.206'),('.52','.54'),('.708','.733'),('.965','.985')];vs=[rt(pm,a,b)for a,b in rootbs];nm=d['me'];W=[pp(d['HH'],q)/nz(pp([(j+1)*d['T'][j+1]for j in range(len(d['T'])-1)],q))for q in nm+vs];vv=h0['v'];lc=P(d['lc']);corr=P(d['corr'])
 def nvalue(t):return (lc(t)-pm(t)*corr(t))/nz(t-tau)
 r8=rt(h0['D8'],'.84195','.84209');nz(h0['E'][0](r8));old=list(d['rr'])+[l*r8];B5=prod((X-z for z in old),start=P([O]));sig=[www*B5(t) for www,t in zip(W[5:],vs)];extra=[]
 for i in range(4):
  nz(sig[i]);nz(sig[i+1])
  if (sig[i]>0)!=(sig[i+1]>0):extra.append((3*vs[i]+2*vs[i+1])/5)
 for k in range(5-len(extra)):extra.append(A('-.12')-A('.17')*k)
 B10=old+extra;BB=prod((X-t for t in B10),start=P([O]));qq=(X-tau)**2;Cc4=P(inter(vs,[-qq(z)**2/nz(ww*pm.derivative()(z)*BB(z))for z,ww in zip(vs,W[5:])]))
 fresh=[rt(Cc4,vs[i],vs[i+1])for i in range(4)];rr=B10+fresh;GG=prod((X-t for t in rr),start=P([O]));kap=1/nz(Cc4[4]);fg=lambda t:pm(t)/nz(t-tau);rg=lambda t:pm(t)/nz(qq(t));marked=lambda t:(t,kap*qq(t)**2/nz(pm(t)*GG.derivative()(t)),fg(t),rg(t),Z,nvalue(t));measured=lambda j:(nm[j],W[j],Z,Z,Z,(nm[j]/nz(pp(d['HH'],nm[j]))if j else Z));f1=h0['f0']['f'][1];hh=h0['f0']['hf'][1];hid=(l*u,Z,f1,f1/nz(l*u-tau),hh,Z)
 for i,t in enumerate(rr):
  nz(t-tau);nz(pm(t))
  for v in rr[:i]:nz(v-t)
 for t0 in nm:
  for r0 in rr:nz(r0-t0)
 stage=[measured(0),hid,*map(marked,old[:4]),measured(1),marked(old[4]),marked(extra[0]),measured(2),measured(3),*map(marked,extra[1:]+fresh),measured(4)]
 c,b,f,g,h,v=map(list,zip(*stage));cx=[z/l for z in c];S,tg=h0['io'](cx,f,h,v);pre=[row+[Z]*13 for row in h0['pre']];M8=M([r[:8]for r in S[:8]]);nz(M8.det());pre.append(M8.solve(M([[w[7]]for w in tg[:8]])).entries()+[Z]*12);M9=M([row[:9]for row in S]);nz(M9.det())
 for i in range(8,20):pre.append(M9.solve(M([[w[i]]for w in tg])).entries()+[Z]*11)
 for i,ri in enumerate(pre):check([dot(ri,v0)-target[i]for v0,target in zip(S,tg)],'1e-85')
 a=[[l*x for x in row]for row in pre];L,T=adj(c,b,g,nadj);base=20-nadj
 def lA(q,a):return [sum((q[i]*a[i][j]for i in range(20)),Z)for j in range(20)]
 res=[[z-y for z,y in zip(t,lA(q,a))]for q,t in zip(L,T)];check([dot(v0,rr0)for v0 in S for rr0 in res],'1e-78');hm=M([q[base:]for q in L]);nz(hm.det());add0=hm.solve(M(res)).tolist();check([z for i,row in enumerate(add0,base)for j,z in enumerate(row)if j>i],'1e-72')
 for i,row in enumerate(add0,base):
  for j,v0 in enumerate(row):
   if j<=i:a[i][j]+=v0
 for i,row in enumerate(a):
  check([dot(row,v0)-l*q[i]for v0,q in zip(S,tg)],'1e-62');assert all(x.is_zero()for x in row[i+1:])
 for row,target in zip(L,T):check([z-y for z,y in zip(lA(row,a),target)],'1e-63')
 print('physical',len(c),'measured in slot 7',c[6].str(12),'true fourth vector',v[6].str(12),'new eighth physical',c[7].str(12),'candidate self tap',a[7][7].str(10),'available donor ranks',M8.det().str(8),M9.det().str(8),'adjoints',nadj,hm.det().str(8),'time-14 annihilator checks')
 rows=[[B*t**j for B,t in zip(b,c)]for j in range(8)]+[[B*gg*t**j for B,gg,t in zip(b,g,c)]for j in range(5)]+[[B*gg*ff for B,gg,ff in zip(b,g,f)]];check([dot(q,v)for q in rows],'1e-75');check([dot(q,[ff*t**j for ff,t in zip(f,c)])for j in range(3)for q in rows],'1e-75')
 return locals()
