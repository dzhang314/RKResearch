from twoliteral import *
from qmatch import A,M,P,nz,check,D
from flint import ctx
ctx.dps=300;Z=A(0);O=A(1)
def rt(fun,lo,hi,n=900):
 l,u=A(lo),A(hi);a,b=fun(l),fun(u);assert (a>0 and b<0)or(a<0 and b>0),(str(a),str(b))
 for _ in range(n):
  m=(l+u)/2;v=fun(m)
  if (v>0 and a>0)or(v<0 and a<0):l=m;a=v
  elif (v>0 and b>0)or(v<0 and b<0):u=m;b=v
  else:break
 return (l+u)/2+A(0,(u-l)/2)
def scalar(t,l,d,ret=False):
 st=fifth(d,t);fc,tc=st['F'],st['tau'];ts=d['ts']+[t];fs=d['fs']+[fc];pc=inter(ts,fs);p=[z/l**j for j,z in enumerate(pc)];m=[sum((v/((i+j+2)*(i+j+3))for j,v in enumerate(p)),t*0)for i in range(8)];w=solve([[m[i+j]for j in range(3)]for i in range(3)],[-m[i+3]for i in range(3)])+[t*0+1];gates=[dot(w,m[k:k+4])for k in (3,4)];return locals()if ret else gates
def geo():
 y=rt(lambda y:4875*y**3-9546*y*y+9007*y-5136,'1.14','1.15');a,b,c=qdata(y,only=True);nz(c);disc=b*b-4*a*c;assert disc>0;ff=[(-b+v*disc.sqrt())/(2*c)for v in (-1,1)];f4=next(v for v in ff if A('-.0002')<v<A('-.00019'));dd=qdata(D(y),D(f4));data=qdata(y,f4)
 def fn(x):
  v=scalar(D(x[0],[O,Z]),D(x[1],[Z,O]),dd);return M([[w.v]for w in v]),M([w.d for w in v])
 xm=[A('.4225483881619964'),A('.6413030786831849')]
 for _ in range(5):
  f,j=fn(xm);corr=j.solve(f).entries();xm=[(x-y).mid()for x,y in zip(xm,corr)]
 f,j=fn(xm);J=j.inv();rad=A('1e-143');box=[x+A(0,rad)for x in xm];_,jb=fn(box);delta=M([[1,0],[0,1]])-J*jb;rho=max(sum(abs(v).upper()for v in row)for row in delta.tolist());err=max(abs(v).upper()for v in(J*f).entries());assert err+rho*rad<rad
 t,l=box;st=scalar(t,l,data,True);ppc=P(st['p']);mc=P(st['w']);vir=[rt(ppc,lo,hi,650)for lo,hi in [('.062','.071'),('.208','.218'),('.503','.514'),('.555','.566')]];mes=[Z]+[rt(mc,lo,hi,650)for lo,hi in [('.432','.44'),('.78','.80'),('.93','.94')]]+[O];hh=P(hull(mes+vir));Q10=[sum((hh[k]/(k-j)for k in range(j+1,len(hh))),Z)for j in range(len(hh)-1)];cw=[pp(Q10,v)/nz(hh.derivative()(v))for v in mes+vir];check([sum((w*x**j for w,x in zip(cw,mes+vir)),Z)-O/(j+1)for j in range(14)],'1e-100');[nz(v)for v in cw];check([data['qr'][0],data['qr'][1],data['qr4'][1],st['st']['disc']],'1e-100');nz(ppc[4]);nz(ppc(l*st['tc']))
 return locals()
def polar():
 g=geo();data=g['data'];d=g['st'];s,l,fc,tau,rr,fs=[d[k]for k in ('t','l','fc','tc','ts','fs')];r,ss,fh,hh,k,GH,B,L=[data[k]for k in ('r','s','fh','hh','k','GH','B','L')];p0=P(d['pc']);U0,V0=map(P,[data['U'],data['V']]);M4=P(data['N']);xx=P([Z,O]);U=(xx-tau)*U0-U0[3]*M4;V=(xx-tau)*V0-V0[3]*M4;w5=data['inputs'](rr[:4],fs[:4],s,fc,True,data['U'],d['st']['w'])[4]
 rows=[[Z],[r/2,r/2],[ss/2,Z,ss/2]]+data['rs']+[w5];c=[Z,r,ss]+rr;f=[Z,*fh]+fs;h=[Z,*hh]+[Z]*5
 def block(t,F,h0,g0):
  return [[O,t,t*t,t**3,t**4,h0,t*h0,F,t**5,t*F],[t,t*t/2,t**3/3+h0,t**4/4+k*F,t**5/5+pp(B,t)*F,F,pp(GH,t)*F,pp(L,t)*F,t**6/6+g0*U(t),g0*V(t)]]
 S,T=zip(*[block(t,F,H,F/nz(t-tau))for t,F,H in zip(c,f,h)]);S=list(S);T=list(T);hidden=[]
 for j in range(10):
  a,b=[(dot(rows[i],[q[j]for q in S[:i+1]])-T[i][j])/h[i]for i in (1,2)];beta=(b-a)/(ss-r);hidden.append([a-r*beta,beta])
 for j in range(10):
  for i in range(8):T[i][j]+=h[i]*pp(hidden[j],c[i])
 check([dot(row0,[v[j]for v in S[:i+1]])-T[i][j]for i,row0 in enumerate(rows)for j in range(10)],'1e-90')
 def rowact(t,mark=True):
  f0=p0(t)if mark else Z;return block(t,f0,Z,f0/nz(t-tau)if mark else Z)
 def det9(t):
  z,tt=rowact(t);return M(S+[z,tt]).det()
 t9=rt(det9,'.4329','.4336',650);s9,tg9=rowact(t9);basis=list(range(9));N=M([[r[j]for r in S+[s9]]for j in basis]);nz(N.det());w9=N.solve(M([[tg9[j]]for j in basis])).entries();check([dot(w9,[v[j]for v in S+[s9]])-tg9[j]for j in range(10)],'1e-70');rows.append(w9);S.append(s9);T.append(tg9)
 tm=g['mes'][1]/l;s10,tg=rowact(tm,False);S10=M(S+[s10]);nz(S10.det());w10=S10.transpose().solve(M([[v]for v in tg])).entries();rows.append(w10);S.append(s10);T.append(tg)
 print('geometry',*[a.str(14)for a in [r,ss,g['y'],g['f4'],s,l,tau]],'real contraction',g['jb'].det().str(10));print('four real virtual and three new measured clocks',*[v.str(12)for v in g['vir']+g['mes'][1:4]]);print('true ninth, marked self, tenth forward determinant',t9.str(13),w9[-1].str(10),S10.det().str(10));return locals()
if __name__=='__main__':polar()
