from qmatch import *
from math import prod
def inlet():
 p,d,gc=joint();u,a,z,e,l=map(p.get,('u','a','z','e','l'));f0=p['f'];cs=list(f0['c'])+[e];h=list(f0['hf'])+[Z];fs=list(f0['f'])+[Z];pre=[r+[Z]*(7-len(r))for r in f0['ref']]+[f0['r4']+[Z]];X=P([Z,O]);T=l*X;R=T-d['tau'];F=P(d['pc'])(T);VV=P(d['lc'])(T)-F*P(d['corr'])(T);G0=lambda x:pp(d['pc'],x)/nz((x-d['tau'])**2);mu=p['E4']/nz(d['V4']);nu=p['F4']/nz(d['V4']);B3,B4,Bf,U,V=map(lambda k:P(f0[k][1]),['T3','T4','Tf','T5','Tcf']);hq=[f0[k][2]for k in ['T3','T4','Tf','T5','Tcf']];v=[Z]*5+[d['V4'],d['S0']];bi=[R*X**j for j in range(5)]+[P([]),F,R*X**5,X*F];bt=[R*X,R*X**2*(O/2),R*X**3*(O/3),R*X**4*(O/4)+F*B3,R*X**5*(O/5)+F*B4,F,F*Bf,R*X**6*(O/6)+F*U+mu*VV,F*V+nu*VV]
 def io(c,ff,hh,vv):
  S=[[x**j for x in c]for j in range(5)]+[hh,ff,[t**5 for t in c],[f*t for f,t in zip(ff,c)]];tg=[c,[t*t/2 for t in c],[t**3/3+y for t,y in zip(c,hh)],[t**4/4+B3(t)*z+hq[0]*y for t,z,y in zip(c,ff,hh)],[t**5/5+B4(t)*z+hq[1]*y for t,z,y in zip(c,ff,hh)],ff,[Bf(t)*z+hq[2]*y for t,z,y in zip(c,ff,hh)],[t**6/6+U(t)*z+mu*v+hq[3]*y for t,z,y,v in zip(c,ff,hh,vv)],[V(t)*z+nu*v+hq[4]*y for t,z,y,v in zip(c,ff,hh,vv)]];return S,tg
 S,tg=io(cs,fs,h,v);A7=M(S[:7]);nz(A7.det());pre.append(A7.solve(M([[t[-1]]for t in tg[:7]])).entries())
 for r0,i in zip(pre,range(7)):check([dot(r0,q)-g[i]for q,g in zip(S,tg)])
 E=[];W=[]
 for k in (7,8):
  vv=M(S[:7]).transpose().solve(M([[x]for x in S[k]])).entries();E.append(bi[k]-sum((q*t for q,t in zip(bi,vv)),P([])));W.append(bt[k]-sum((q*t for q,t in zip(bt,vv)),P([])))
 D8=E[0]*W[1]-E[1]*W[0];return locals()
