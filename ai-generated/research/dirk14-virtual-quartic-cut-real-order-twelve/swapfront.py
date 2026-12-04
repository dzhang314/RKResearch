from geo13 import *
def front():
 bx,jd,g=verified();p,vs,me,m=g['p'],g['vs'],g['me'],g['m'];n=me[1];last=me[0];z,o=Z,O;D=[];Rg=[];cp=[];cards=[]
 assert min(g['wt'])>0;nz(pp(p,O))
 for i,v in enumerate(vs):
  ca=hull(vs[:i]+vs[i+1:]);cards.append(ca);cp.append(pp(ca,v));loc=pp(pri(mul([z,m,-o],ca)),m);D.append(-v*(m-v)/nz(loc));Rg.append(-pp(g['M0'],v)/nz(g['fun'](0,ca)))
 b30=inter(vs,D);kap1=1/nz(b30[3]);b3=[v*kap1 for v in b30];r3=[rt(P(b3),a,b,610)for a,b in [('.770','.786'),('.203','.217'),('.546','.560')]];[nz(P(b3).derivative()(t))for t in r3];X=[z,o];T3=add([b3[0]*v for v in p],b3,-p[0])
 # For each third-row gate: direct virtual cardinal formula for J²F(m), and direct residue coefficient.
 for f in (mul(X,b3),T3):
  j2=pp(pri(pri(f)),m);k2=-sum((pp(pri(f),v)/(de*pp(b3,v))for de,v in zip(cp,vs)),z);check([j2,k2,k2-(j2-pp(pri(f),m)*g['G1']/(m*pp(p,m)))/kap1],'1e-89')
 hm=hull([z,m,n]);lam=[-pp(hm,v)/nz(cp[j]*pp(b3,v))for j,v in enumerate(vs)];L0=[sum((wi*v**j for wi,v in zip(lam,vs)),z)for j in range(3)];J0=[pp(pri([z]*j+hm),n)for j in range(3)];num=[z]
 for wi,v,co in zip(lam,vs,cards):num=add(num,co,wi*determinant([J0,L0,[o,v,v*v]]))
 check([num[3]],'1e-91');nz(num[2]);w=rt(P(num[:3]),'.690','.703',605);nz(P(num[:3]).derivative()(w));Mw=[sum((u*v**j/(v-w)for u,v in zip(lam,vs)),z)for j in range(3)];dr=M([[L0[j],Mw[j]]for j in(0,1)]);nz(dr.det());beta,G=dr.solve(M([[J0[j]]for j in (0,1)])).entries();check([beta*L0[2]+G*Mw[2]-J0[2]],'1e-84');C0=G-beta*w;C1=beta
 hroot=bx[2];B4=P(hull(r3+[w]));qv=[R/nz(B4(v))for v,R in zip(vs,Rg)];V0=inter(vs,qv);V1=inter(vs,[v*R for v,R in zip(vs,qv)]);pole=V1[3]/nz(V0[3]);H=add(V1,V0,-pole);check([H[3]],'1e-85');nz(H[2]);late=[rt(P(H[:3]),a,b,600)for a,b in [('.473','.481'),('.575','.584')]];[nz(P(H[:3]).derivative()(t))for t in late];rs=r3+[w,*late,hroot];B6=P(hull(rs[:-1]));B7=P(hull(rs));rat=[B6(v)/nz(r0*(v-pole))for r0,v in zip(Rg,vs)];nz(rat[0]);check([x-rat[0]for x in rat[1:]],'1e-82');Q=P([-pole,o]);t1,x,y=r3;r=t1/3;s=2*t1/3;ds=[r,s];h=[v**3/6 for v in ds];fh=[v*g/2 for v,g in zip(ds,h)];f=lambda t:pp(p,t);mk=[f(v)for v in r3];ch=[u*g for u,g in zip(ds,h)];cc1=[z,r,s,t1];w1=solve([[t**j for t in cc1]for j in range(3)]+[[z,*h,z]],[t1,t1**2/2,t1**3/3,mk[0]]);k=(dot(w1,[v**3 for v in cc1])-t1**4/4)/mk[0];cc2=cc1+[x];w2=solve([[v**j for v in cc2]for j in range(4)]+[[z,*h,z,z]],[x,x**2/2,x**3/3,x**4/4+k*mk[1],mk[1]]);gh=[];bb=[];ll=[]
 for t,fn,cn,ww,fs in [(t1,mk[0],cc1,w1,[z,*fh,mk[0]]),(x,mk[1],cc2,w2,[z,*fh,*mk[:2]])]:
  gh.append(dot(ww[1:3],ch)/fn);bb.append((dot(ww,[v**4 for v in cn])-t**5/5)/fn);ll.append(dot(ww,fs)/fn)
 gh,B,L=[inter(r3[:2],v)for v in(gh,bb,ll)];hi=pp(gh,y);wh=[mk[2]*(s-hi)/((s-r)*h[0]),mk[2]*(hi-r)/((s-r)*h[1])];sm=[z,z,z,k*mk[2]];sv=[z]+r3;re=solve([[v**j for v in sv]for j in range(4)],[y**(j+1)/(j+1)+sm[j]-dot(wh,[v**j for v in ds])for j in range(4)]);w3=[re[0],*wh,*re[1:]];wmr=[kap1/nz(f(u)*P(b3).derivative()(u))for u in r3];wm=[m-sum(wmr,z),z,z,*wmr,z];rows=[[z],[r/2,r/2],[s/2,z,s/2],w1,w2,w3,wm];c=[z,r,s,*r3,m,w,n,*late,last,hroot];hd=[z,*h]+[z]*10;mark=[z,*fh,*mk,z,f(w),z,f(late[0]),f(late[1]),z,f(hroot)];gg=[fn/nz(Q(t))for t,fn in zip(c,mark)]
 def shell(t,H,F,U=None,V=None):
  gv=F/Q(t);return [o,t,t*t,t**3,t**4,H,t*H,F,t**5,t*F],[t,t*t/2,t**3/3+H,t**4/4+k*F,t**5/5+pp(B,t)*F,F,pp(gh,t)*F,pp(L,t)*F,t**6/6+(pp(U,t)*gv if U else z),pp(V,t)*gv if V else z]
 S=[shell(*q)[0]for q in zip(c,hd,mark)];A8=M([[a[j]for a in S[:8]]for j in range(8)]);nz(A8.det());rows.append(A8.solve(M([[v]for v in shell(w,z,f(w))[1][:8]])).entries());ii=(3,4,5,7);tt=[c[i]for i in ii];uf=[(dot(rows[i],[v[8]for v in S[:i+1]])-c[i]**6/6)*Q(c[i])/mark[i]for i in ii];vf=[dot(rows[i],[v[9]for v in S[:i+1]])*Q(c[i])/mark[i]for i in ii];U,V=inter(tt,uf),inter(tt,vf);nz(pp(U,pole));nwi=[(C0+C1*u)/nz(f(u)*B4.derivative()(u))for u in tt];piv=[z,m,n];nm=solve([[u**j for u in piv]for j in range(3)],[n**(j+1)/(j+1)-dot(nwi,[u**j for u in tt])for j in range(3)]);wn=[nm[0],z,z,*nwi[:3],nm[1],nwi[3],nm[2]];rows.append(wn);A10=M(S[:10]).transpose();nz(A10.det());T=[shell(*q,U,V)[1]for q in zip(c,hd,mark)];corr=[]
 for j in range(10):
  sh=[(dot(rows[i],[v[j]for v in S[:i+1]])-T[i][j])/hd[i]for i in(1,2)];hh=inter(ds,sh);corr.append(hh)
  for i in range(13):T[i][j]+=hd[i]*pp(hh,c[i])
 for i in range(9,13):rows.append(A10.solve(M([[v]for v in T[i]])).entries()+[z]*(i-9))
 check([dot(row,[v[j]for v in S[:i+1]])-T[i][j]for i,row in enumerate(rows)for j in range(10)],'1e-65');allp=c+vs+[o];[nz(v-u)for i,v in enumerate(allp)for u in allp[:i]];[nz(Q(t))for t in allp];assert all(z<v<o for v in allp[1:-1]);print('Jacobi parameters, joint original scalar Jacobian and minimum positive scalar mass',*[v.str(12)for v in bx],jd.str(9),min(g['wt']).str(10));print('first measured, free fourth rough, second measured, two hull roughs and pole',*[v.str(12)for v in (m,w,n,*late,pole)]);print('genuine front',len(rows),'rows, 130 input-image entries, ninth quadratic slope',P(num[:3]).derivative()(w).str(8),'grade-six nonpolynomial mark',pp(U,pole).str(9),'tenth physical determinant',A10.det().str(9));return locals()
if __name__=='__main__':front()
