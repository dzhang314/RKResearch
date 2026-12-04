from pinned import *
rootbins=[('.05','.07'),('.18','.2'),('.345','.37'),('.492','.513'),('.635','.655'),('.8','.82'),('.93','.95')]
j5,j6,j7=[jac(n)for n in (5,6,7)]
def scal(a,b,ret=False):
 ty=type(a);z=ty(0);o=ty(1);p7=add(add(j7,j6,a),j5,b);poly=P([t.v if isinstance(t,J)else t for t in p7]);rr=[]
 for ll,uu in rootbins:
  v=rt(poly,ll,uu,690);der=nz(poly.derivative()(v));rr.append(J(v,[-(P(j6)(v)*D+P(j5)(v)*E)/der for D,E in zip(a.d,b.d)])if isinstance(a,J)else v)
 nodes=[z,*rr,o];HH=mul([z,-o,o],p7);aux=[sum((HH[k]/(k-j)for k in range(j+1,10)),z)for j in range(9)];dh=[j*HH[j]for j in range(1,10)];wt=[pp(aux,t)/pp(dh,t)for t in nodes];me=[rr[i]for i in(0,2,4)];vs=[rr[i]for i in (1,3,5,6)];p=hull(vs);m=me[2];M0=hull([z]+me);W=[wt[i+1]*(1-rr[i])*pp(p,rr[i])for i in(0,2,4)]
 def fun(j,S):return sum((wi*(1-mi)**j*pp(pri(mul(M0,S)),mi)for wi,mi in zip(W,me)),z)
 L0=[fun(0,[z]*j+[o])for j in range(4)];L1=[fun(1,[z]*j+[o])for j in range(3)];G0=determinant([L0[:3],L0[1:],L1]);jp=pri([z]+p);G1=pp(jp,m);return locals()if ret else[G0,G1]
def get():
 box,det,rho,off=contraction(scal,['-.00535723236','.0401124223'],2,radius='1e-110');g=scal(*box,True);vs,p,m,me=[g[k]for k in('vs','p','m','me')];assert min(g['wt'])>0;nz(g['L0'][0]*g['L0'][2]-g['L0'][1]**2);xp=[Z,O];pr0=p[0];Dm=[];Rg=[];cp=[]
 for i,w in enumerate(vs):
  ca=hull(vs[:i]+vs[i+1:]);cp.append(pp(ca,w));local=pp(pri(mul([Z,m,-O],ca)),m);Dm.append(-w*(m-w)/nz(local));Rg.append(-pp(g['M0'],w)/nz(g['fun'](0,ca)))
 R=[inter(vs,[d*z**i for d,z in zip(Dm,vs)])for i in range(2)];T=[add([ri[0]*q for q in p],ri,-pr0)for ri in R];JT=[pri(q)for q in T];H=[inter(vs,[pp(q,z)/d for z,d in zip(vs,Dm)])for q in JT]
 # Independent zero identities: direct cardinal primitives and the explicit finite-residue formula.
 for i,t0 in enumerate(T):
  j2=pp(pri(pri(t0)),m);s2=pr0*sum(((m-z)*z**i/c0 for z,c0 in zip(vs,cp)),Z);check([j2,s2,j2-s2,H[i][3],H[i][3]+j2-pp(JT[i],m)*g['G1']/(m*pp(p,m))],'1e-82')
 # The analytic proof in README.md makes both discarded cubic coefficients exactly zero.
 un=rt(lambda u:pp(H[1][:3],u)-u*pp(H[0][:3],u),'1.317','1.326',580);h34=add(H[1][:3],mul([Z,-O],H[0][:3]));nz(P(h34).derivative()(un));rv=[(v-un)*di for v,di in zip(vs,Dm)];pol=inter(vs,rv);[nz(v)for v in rv]
 def num(t):
  a=pp(pol,t);b=pp(p,t);raw=add([a*v for v in p],pol,-b);n=[Z]*4;n[3]=raw[4]
  for k in (2,1,0):n[k]=raw[k+1]+t*n[k+1]
  jn=pri([Z]+n);return sum(((z-t)*pp(jn,z)/(d*rz)for z,d,rz in zip(vs,cp,rv)),Z),n
 t4=rt(lambda t:num(t)[0],'.612','.619',570);kappa=-pp(p,t4)/nz(pp(pol,t4));nz(kappa);b4=add(p,pol,kappa);b3=[q/nz(pp(pol,t4))for q in num(t4)[1]];rt3=[rt(P(b3),a,b,550)for a,b in [('0.45','0.455'),('-1.61','-1.58'),('.177','.190')]];rr=[*rt3,t4];ck=pp(P(b3).derivative().coeffs(),rt3[0]);[nz(P(b3).derivative()(z))for z in rt3];nz(pp(b4,Z));nz(pp(p,t4))
 gc=[z/r for z,r in zip(rv,Rg)];fc=[inter(vs,[u*z**i for u,z in zip(gc,vs)])for i in range(3)];mm=M([[fc[i][j]for i in range(2)]for j in [2,3]]);nz(mm.det());xx=mm.solve(M([[-fc[2][2]],[-fc[2][3]]])).entries();p2=xx+[O];late=[rt(P(p2),v,w,530)for v,w in [('.14','.152'),('.557','.569')]];q=inter(vs,[u*pp(p2,z)for u,z in zip(gc,vs)]);nz(q[1]);pole=-q[0]/q[1];check(q[2:],'1e-72');both=rr+late;B6=hull(both);rat=[pp(B6,z)/(d*(z-pole))for d,z in zip(Rg,vs)];nz(rat[0]);check([z-rat[0]for z in rat[1:]],'1e-64');phys=[Z,rr[0]/3,2*rr[0]/3,*both];allp=phys+me+vs+[O];[nz(t-w)for i,t in enumerate(allp)for w in allp[:i]];[nz(t-pole)for t in allp];nz(t4-un)
 print('changed scalar parameters and original two-equation Jacobian',*[v.str(14)for v in box],det.str(11),'min scalar mass',min(g['wt']).str(11));print('first measured, auxiliary cubic root, fourth rough',*[v.str(13)for v in [m,un,t4]],'distinct with nonzero separating difference',(un-t4).str(10));print('physical first four roughs',*[v.str(13)for v in rr],'two later mandated clocks',*[v.str(12)for v in late],'pole',pole.str(12));return locals()
def actual():
 k=get();g=k['g'];rr,late,p,pole,m,Rg,vs=[k[n]for n in('rr','late','p','pole','m','Rg','vs')];o=O;z=Z;t1,x,y,t4=rr;r=t1/3;s=2*t1/3;ds=[r,s];h=[v**3/6 for v in ds];fh=[v*y/2 for v,y in zip(ds,h)];ch=[q*v for q,v in zip(ds,h)];F=lambda t:pp(p,t)/4;ff=[F(v)for v in rr];c1=[z,r,s,t1];w1=solve([[v**j for v in c1]for j in range(3)]+[[z,*h,z]],[t1,t1*t1/2,t1**3/3,ff[0]]);kk=(dot(w1,[v**3 for v in c1])-t1**4/4)/ff[0];c2=c1+[x];w2=solve([[v**j for v in c2]for j in range(4)]+[[z,*h,z,z]],[x,x*x/2,x**3/3,x**4/4+kk*ff[1],ff[1]]);gh=[];bb=[];ll=[]
 for t,fn,cn,w,fs in [(t1,ff[0],c1,w1,[z,*fh,ff[0]]),(x,ff[1],c2,w2,[z,*fh,*ff[:2]])]:
  gh.append(dot(w[1:3],ch)/fn);bb.append((dot(w,[v**4 for v in cn])-t**5/5)/fn);ll.append(dot(w,fs)/fn)
 D,B,L=[inter(rr[:2],v)for v in (gh,bb,ll)];rows=[w1,w2]
 for i in(2,3):
  t=rr[i];fn=ff[i];ds0=[z]+rr[:i+1];d=pp(D,t);wh=[fn*(s-d)/((s-r)*h[0]),fn*(d-r)/((s-r)*h[1])];n=len(ds0);cs=[z,z,z,kk*fn,pp(B,t)*fn];w=solve([[v**j for v in ds0]for j in range(n)],[t**(j+1)/(j+1)+cs[j]-dot(wh,[v**j for v in ds])for j in range(n)]);rows.append([w[0],*wh,*w[1:]])
 U=[];V=[]
 for i,(t,fn,w) in enumerate(zip(rr,ff,rows)):
  c=[z,r,s,*rr[:i+1]];fv=[z,*fh,*ff[:i+1]];U.append((dot(w,[v**5 for v in c])-t**6/6)*(t-pole)/fn);V.append(dot(w,[q*gg for q,gg in zip(c,fv)])*(t-pole)/fn)
 U,V=inter(rr,U),inter(rr,V);bs= P(k['b4']);wi=[k['kappa']*(u-k['un'])/nz(pp(p,u)*bs.derivative()(u))for u in rr];[nz(b0)for b0 in wi];w0=m-sum(wi,z);wm=[w0,z,z,*wi,z];alt=solve([[u**j for u in [z,*rr]]for j in range(5)],[m**(j+1)/(j+1)for j in range(5)]);check([b-t for b,t in zip(alt,[w0,*wi])],'1e-62');physical=[[z],[r/2,r/2],[s/2,z,s/2],*rows,wm]
 c=[z,r,s,*rr,m];hd=[z,*h,*([z]*5)];mk=[z,*fh,*ff,z]
 def cols(t,H,f):
  gv=f/(t-pole);return [o,t,t*t,t**3,t**4,H,t*H,f,t**5,t*f],[t,t*t/2,t**3/3+H,t**4/4+kk*f,t**5/5+pp(B,t)*f,f,pp(D,t)*f,pp(L,t)*f,t**6/6+pp(U,t)*gv,pp(V,t)*gv]
 S,T=[list(v)for v in zip(*[cols(*t)for t in zip(c,hd,mk)])]
 for j in range(10):
  zz=[(dot(physical[i],[v[j]for v in S[:i+1]])-T[i][j])/hd[i]for i in(1,2)];lh=inter(ds,zz)
  for i in range(8):T[i][j]+=hd[i]*pp(lh,c[i])
 check([dot(w,[v[j]for v in S[:i+1]])-T[i][j]for i,w in enumerate(physical)for j in range(10)],'1e-60');print('original physical rows and input-image equalities',len(physical),len(physical)*10,'measured coefficients on four roughs',*[w.str(10)for w in wi],'diagonal exactly',wm[-1].str(3))
 for t,fn in [(u,F(u))for u in late]+[(u,z)for u in k['me'][:2]]:
  ss,tt=cols(t,z,fn);v=M(S+[ss,tt]).det();nz(v);print('allowed ninth clock',t.str(11),'original ten-by-ten determinant',v.str(11))
 return locals()
if __name__=='__main__':actual()
