from previous import *
rootbins=[('.05','.068'),('.167','.185'),('.299','.315'),('.438','.451'),('.618','.636'),('.799','.813'),('.931','.946')]
j5,j6,j7=[jac(n)for n in (5,6,7)]
def scal(a,b,ret=False):
 ty=type(a);z=ty(0);o=ty(1);p7=add(add(j7,j6,a),j5,b);poly=P([t.v if isinstance(t,J)else t for t in p7]);rr=[]
 for ll,uu in rootbins:
  v=rt(poly,ll,uu,690);der=nz(poly.derivative()(v));rr.append(J(v,[-(P(j6)(v)*D+P(j5)(v)*E)/der for D,E in zip(a.d,b.d)])if isinstance(a,J)else v)
 nodes=[z,*rr,o];HH=mul([z,-o,o],p7);aux=[sum((HH[k]/(k-j)for k in range(j+1,10)),z)for j in range(9)];dh=[j*HH[j]for j in range(1,10)];wt=[pp(aux,t)/pp(dh,t)for t in nodes];me=[rr[i]for i in(1,3,6)];vs=[rr[i]for i in (0,2,4,5)];p=hull(vs);m=me[1];M0=hull([z]+me);W=[wt[i+1]*(1-rr[i])*pp(p,rr[i])for i in(1,3,6)]
 def fun(j,S):return sum((wi*(1-mi)**j*pp(pri(mul(M0,S)),mi)for wi,mi in zip(W,me)),z)
 L0=[fun(0,[z]*j+[o])for j in range(4)];L1=[fun(1,[z]*j+[o])for j in range(3)];G0=determinant([L0[:3],L0[1:],L1]);jp=pri([z]+p);G1=pp(jp,m);return locals()if ret else[G0,G1]
def front():
 bx,jd,rho,off=contraction(scal,['.1424360513','.0390141347'],2,radius='1e-124');g=scal(*bx,True);p,vs,me,m=g['p'],g['vs'],g['me'],g['m'];n=me[0];last=me[2];z,o=Z,O;D=[];Rg=[];cp=[];cards=[]
 assert min(g['wt'])>0;nz(g['L0'][0]*g['L0'][2]-g['L0'][1]**2)
 for i,v in enumerate(vs):
  ca=hull(vs[:i]+vs[i+1:]);cards.append(ca);cp.append(pp(ca,v));loc=pp(pri(mul([z,m,-o],ca)),m);D.append(-v*(m-v)/nz(loc));Rg.append(-pp(g['M0'],v)/nz(g['fun'](0,ca)))
 b30=inter(vs,D);kap1=1/nz(b30[3]);b3=[v*kap1 for v in b30];r3=[rt(P(b3),a,b,610)for a,b in [('.389','.399'),('.031','.041'),('.21','.22')]];[nz(P(b3).derivative()(t))for t in r3];X=[z,o];T3=add([b3[0]*v for v in p],b3,-p[0])
 # For each third-row gate: direct virtual cardinal formula for J²F(m), and direct residue coefficient.
 for f in (mul(X,b3),T3):
  j2=pp(pri(pri(f)),m);k2=-sum((pp(pri(f),v)/(de*pp(b3,v))for de,v in zip(cp,vs)),z);check([j2,k2,k2-(j2-pp(pri(f),m)*g['G1']/(m*pp(p,m)))/kap1],'1e-89')
 hm=hull([z,m,n]);lam=[-pp(hm,v)/nz(cp[j]*pp(b3,v))for j,v in enumerate(vs)];L0=[sum((wi*v**j for wi,v in zip(lam,vs)),z)for j in range(3)];J0=[pp(pri([z]*j+hm),n)for j in range(3)];num=[z]
 for wi,v,co in zip(lam,vs,cards):num=add(num,co,wi*determinant([J0,L0,[o,v,v*v]]))
 check([num[3]],'1e-91');nz(num[2]);w=rt(P(num[:3]),'.089','.100',605);nz(P(num[:3]).derivative()(w));Mw=[sum((u*v**j/(v-w)for u,v in zip(lam,vs)),z)for j in range(3)];dr=M([[L0[j],Mw[j]]for j in(0,1)]);nz(dr.det());beta,G=dr.solve(M([[J0[j]]for j in (0,1)])).entries();check([beta*L0[2]+G*Mw[2]-J0[2]],'1e-84');C0=G-beta*w;C1=beta
 qv=[R/D0 for R,D0 in zip(Rg,D)];V0=inter(vs,qv);V1=inter(vs,[v*f for v,f in zip(vs,qv)]);pole=pp(V1,w)/nz(pp(V0,w));H=add(V1,V0,-pole);nz(H[3]);coef2=[H[1]+w*(H[2]+w*H[3]),H[2]+w*H[3],H[3]];late=[rt(P(coef2),a,b,600)for a,b in [('.750','.762'),('.863','.875')]];B4=P(hull(r3+[w]));rs=r3+[w,*late];B6=P(hull(rs));rat=[B6(v)/nz(r0*(v-pole))for r0,v in zip(Rg,vs)];nz(rat[0]);check([x-rat[0]for x in rat[1:]],'1e-82');Q=P([-pole,o]);t1,x,y=r3;r=t1/3;s=2*t1/3;ds=[r,s];h=[v**3/6 for v in ds];fh=[v*g/2 for v,g in zip(ds,h)];f=lambda t:pp(p,t);mk=[f(v)for v in r3];ch=[u*g for u,g in zip(ds,h)];cc1=[z,r,s,t1];w1=solve([[t**j for t in cc1]for j in range(3)]+[[z,*h,z]],[t1,t1**2/2,t1**3/3,mk[0]]);k=(dot(w1,[v**3 for v in cc1])-t1**4/4)/mk[0];cc2=cc1+[x];w2=solve([[v**j for v in cc2]for j in range(4)]+[[z,*h,z,z]],[x,x**2/2,x**3/3,x**4/4+k*mk[1],mk[1]]);gh=[];bb=[];ll=[]
 for t,fn,cn,ww,fs in [(t1,mk[0],cc1,w1,[z,*fh,mk[0]]),(x,mk[1],cc2,w2,[z,*fh,*mk[:2]])]:
  gh.append(dot(ww[1:3],ch)/fn);bb.append((dot(ww,[v**4 for v in cn])-t**5/5)/fn);ll.append(dot(ww,fs)/fn)
 gh,B,L=[inter(r3[:2],v)for v in(gh,bb,ll)];hi=pp(gh,y);wh=[mk[2]*(s-hi)/((s-r)*h[0]),mk[2]*(hi-r)/((s-r)*h[1])];sm=[z,z,z,k*mk[2]];sv=[z]+r3;re=solve([[v**j for v in sv]for j in range(4)],[y**(j+1)/(j+1)+sm[j]-dot(wh,[v**j for v in ds])for j in range(4)]);w3=[re[0],*wh,*re[1:]];wmr=[kap1/nz(f(u)*P(b3).derivative()(u))for u in r3];wm=[m-sum(wmr,z),z,z,*wmr,z];rows=[[z],[r/2,r/2],[s/2,z,s/2],w1,w2,w3,wm];c=[z,r,s,*r3,m,w,n,*late,last];hd=[z,*h]+[z]*9;mark=[z,*fh,*mk,z,f(w),z,f(late[0]),f(late[1]),z];gg=[fn/nz(Q(t))for t,fn in zip(c,mark)]
 def shell(t,H,F,U=None,V=None):
  gv=F/Q(t);return [o,t,t*t,t**3,t**4,H,t*H,F,t**5,t*F],[t,t*t/2,t**3/3+H,t**4/4+k*F,t**5/5+pp(B,t)*F,F,pp(gh,t)*F,pp(L,t)*F,t**6/6+(pp(U,t)*gv if U else z),pp(V,t)*gv if V else z]
 S=[shell(*q)[0]for q in zip(c,hd,mark)];A8=M([[a[j]for a in S[:8]]for j in range(8)]);nz(A8.det());rows.append(A8.solve(M([[v]for v in shell(w,z,f(w))[1][:8]])).entries());ii=(3,4,5,7);tt=[c[i]for i in ii];uf=[(dot(rows[i],[v[8]for v in S[:i+1]])-c[i]**6/6)*Q(c[i])/mark[i]for i in ii];vf=[dot(rows[i],[v[9]for v in S[:i+1]])*Q(c[i])/mark[i]for i in ii];U,V=inter(tt,uf),inter(tt,vf);nz(pp(U,pole));nwi=[(C0+C1*u)/nz(f(u)*B4.derivative()(u))for u in tt];piv=[z,m,n];nm=solve([[u**j for u in piv]for j in range(3)],[n**(j+1)/(j+1)-dot(nwi,[u**j for u in tt])for j in range(3)]);wn=[nm[0],z,z,*nwi[:3],nm[1],nwi[3],nm[2]];rows.append(wn);A10=M(S[:10]).transpose();nz(A10.det());T=[shell(*q,U,V)[1]for q in zip(c,hd,mark)];corr=[]
 for j in range(10):
  sh=[(dot(rows[i],[v[j]for v in S[:i+1]])-T[i][j])/hd[i]for i in(1,2)];hh=inter(ds,sh);corr.append(hh)
  for i in range(12):T[i][j]+=hd[i]*pp(hh,c[i])
 for i in range(9,12):rows.append(A10.solve(M([[v]for v in T[i]])).entries()+[z]*(i-9))
 check([dot(row,[v[j]for v in S[:i+1]])-T[i][j]for i,row in enumerate(rows)for j in range(10)],'1e-65');allp=c+vs+[o];[nz(v-u)for i,v in enumerate(allp)for u in allp[:i]];[nz(Q(t))for t in allp];assert all(z<v<o for v in allp[1:-1]);print('Jacobi parameters, joint original scalar Jacobian and minimum positive scalar mass',*[v.str(12)for v in bx],jd.str(9),min(g['wt']).str(10));print('first measured, free fourth rough, second measured, last two roughs and pole',*[v.str(12)for v in (m,w,n,*late,pole)]);print('genuine front',len(rows),'rows, 120 input-image entries, ninth quadratic slope',P(num[:3]).derivative()(w).str(8),'grade-six nonpolynomial mark',pp(U,pole).str(9),'tenth physical determinant',A10.det().str(9));return locals()
if __name__=='__main__':front()
