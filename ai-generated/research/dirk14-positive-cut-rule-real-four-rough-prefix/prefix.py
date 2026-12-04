from priorrule import *
from functools import lru_cache
@lru_cache(None)
def rule0():
 bb,_,_,_=contraction(one,['.049524489181559'],1,radius='1e-155');gg=one(bb[0],True);r0=[]
 for i,z0 in enumerate(gg['vs']):
  ca=hull(gg['vs'][:i]+gg['vs'][i+1:]);der=pp(ca,z0);sk=gg['fun'](0,[v/der for v in ca]);r0.append(-pp(gg['M'],z0)/nz(der*sk))
 return gg,r0
def gate(l,y,a,ret=False):
 gg,_=rule0();ty=type(l);z=ty(0);o=ty(1);r=o/3;s=5*o/9;x=3*o/5;al=-2*o/7;dh=[r,s];h=[v**3/6 for v in dh];fh=[t*v/2 for t,v in zip(dh,h)];f=lambda t:al*pp(gg['pm'],l*t);ts=[o,x,y,a];fs=[f(t)for t in ts];pfirst=fs[0];psecond=fs[1];cc=[z,r,s,o];w=solve([[t**j for t in cc]for j in range(3)]+[[z,*h,z]],[o,o/2,o/3,pfirst]);k=(dot(w,[t**3 for t in cc])-o/4)/pfirst;cc2=cc+[x];w2=solve([[t**j for t in cc2]for j in range(4)]+[[z,*h,z,z]],[x,x*x/2,x**3/3,x**4/4+k*psecond,psecond]);rows0=[w,w2];d0=[[],[],[]]
 for tt,ww,cn,ff,old in [(o,w,cc,pfirst,[z,*fh,pfirst]),(x,w2,cc2,psecond,[z,*fh,pfirst,psecond])]:
  for ar,vv in zip(d0,[dot(ww[1:3],[g*j for g,j in zip(dh,h)])/ff,(dot(ww,[v**4 for v in cn])-tt**5/5)/ff,dot(ww,old)/ff]):ar.append(vv)
 GH,B,L=[inter([o,x],vs)for vs in d0]
 def row(old,t,T=None,U=None):
  F=f(t);ns=[z]+old+[t];c=[z,r,s]+old+[t];n=len(ns);D=pp(GH,t);wh=[F*(s-D)/((s-r)*h[0]),F*(D-r)/((s-r)*h[1])];corr=[z,z,z,k*F,pp(B,t)*F]+([]if n<6 else[F*pp(U,t)/(t-T)]);ws=solve([[q**j for q in ns]for j in range(n)],[t**(j+1)/(j+1)+corr[j]-dot(wh,[q**j for q in dh])for j in range(n)]);ww=[ws[0],*wh,*ws[1:]];mark=[z,*fh]+[f(q)for q in old]+[F];e4=dot(ww,[q**4 for q in c])-t**5/5-pp(B,t)*F;ef=dot(ww,mark)-pp(L,t)*F;return ww,e4,ef
 row3,e30,e31=row(ts[:2],y);row4,_,e41=row(ts[:3],a);rows=rows0+[row3,row4];out=[e30,e31,e41];return locals() if ret else out
def run():
 gg,rg=rule0();box,jac,rho,off=contraction(gate,['.69837531','1.07704839','.62908977'],3,radius='1e-83');l,y,a=box;d=gate(l,y,a,True);r,s,x,ts,fs,fh,h,rows,f=[d[q]for q in['r','s','x','ts','fs','fh','h','rows','f']];vs=gg['vs'];B3=hull([t*l for t in ts[:3]]);et0=[rg0/nz(pp(B3,v))for rg0,v in zip(rg,vs)];s0,s1=inter(vs,et0),inter(vs,[v/l*e for v,e in zip(vs,et0)]);tau=pp(s1,l*a)/nz(pp(s0,l*a));cc=add(s1,s0,-tau);nz(cc[3]);c2=[cc[1]+l*a*(cc[2]+l*a*cc[3]),cc[2]+l*a*cc[3],cc[3]];disc=c2[1]**2-4*c2[0]*c2[2];assert disc>0;zaux=sorted([(-c2[1]+sg*disc.sqrt())/(2*c2[2]*l)for sg in (-1,1)]);zs=[*ts,*zaux];lp=[Z,l*r,l*s]+[l*q for q in zs];allp=lp+gg['me']+vs+[O];
 for i,t in enumerate(allp):
  for u in allp[:i]:nz(t-u)
 for t in allp:nz(t-l*tau)
 B6=hull([t*l for t in zs]);rat=[pp(B6,q)/(v*(q/l-tau))for q,v in zip(vs,rg)];nz(rat[0]);check([v-rat[0]for v in rat[1:]],'1e-65')
 U=[];V=[]
 for i,(t,F,w)in enumerate(zip(ts,fs,rows)):
  c=[Z,r,s,*ts[:i+1]];fu=[Z,*fh,*fs[:i+1]];U.append((dot(w,[q**5 for q in c])-t**6/6)*(t-tau)/F);V.append(dot(w,[q*ff for q,ff in zip(c,fu)])*(t-tau)/F)
 U,V=inter(ts,U),inter(ts,V);physical=[[Z],[r/2,r/2],[s/2,Z,s/2]]+rows;c=[Z,r,s]+ts;hidden=[Z,*h,*([Z]*4)];mark=[Z,*fh,*fs];S=[];T=[]
 for t,F,H in zip(c,mark,hidden):
  S.append([O,t,t**2,t**3,t**4,H,t*H,F,t**5,t*F]);T.append([t,t*t/2,t**3/3+H,t**4/4+d['k']*F,t**5/5+pp(d['B'],t)*F,F,pp(d['GH'],t)*F,pp(d['L'],t)*F,t**6/6+F*pp(U,t)/(t-tau),F*pp(V,t)/(t-tau)])
 for j in range(10):
  err=[(dot(physical[i],[v[j]for v in S[:i+1]])-T[i][j])/hidden[i]for i in (1,2)];hh=inter([r,s],err)
  for i in range(7):T[i][j]+=hidden[i]*pp(hh,c[i])
 check([dot(w,[v[j]for v in S[:i+1]])-T[i][j]for i,w in enumerate(physical)for j in range(10)],'1e-60')
 print('three genuine chronological equations: scale, third rough, fourth rough',*[u.str(15)for u in box],'Jacobian',jac.str(10));print('normalized simple pole and remaining two genuine real *abscissae*',*[v.str(14)for v in [tau,*zaux]],'normalized cubic leading coefficient',cc[3].str(9));print('seven causal physical rows, checked 70 input-image entries; four equal nonzero hull ratios',rat[0].str(11));bad=[]
 for t in zaux:
  ww,_,af=d['row'](ts,t,tau,U);ca=c+[t];fv=mark+[f(t)];acf=dot(ww,[v*g for v,g in zip(ca,fv)])-f(t)*pp(V,t)/(t-tau);nz(af);nz(acf);bad.append((af,acf));print('candidate next rough',t.str(10),'two original compatibility failures',af.str(10),acf.str(10))
 # Divisibility by the original six distinct rough nodes would make these four ratios affine.
 jp=pri([Z]+gg['pm']);jvals=[pp(jp,z)/nz(r0)for z,r0 in zip(vs,rg)];ci=inter(vs,jvals);nz(ci[2]);nz(ci[3]);print('necessary affine interpolation fails: quadratic and cubic coefficients',ci[2].str(14),ci[3].str(14))
 return locals()
if __name__=='__main__':run()
