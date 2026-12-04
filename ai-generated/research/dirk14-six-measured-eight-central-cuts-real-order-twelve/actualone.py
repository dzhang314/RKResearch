from supportone import *
def actual():
    H=support();c=H['c'];b=H['brow'];gf=H['gf'];s=H['s'];g=H['g'];u=rt0[1];cx=[t/s for t in c];rf=H['rf'];pn=g['pnormalized'];f=[pp(pn,x)if i in rf else Z for i,x in enumerate(cx)];hv=[Z]*20;hv[1]=u**3/6;f[1]=hv[1]*u/2
    ref=[[Z],[u/2,u/2],[u/6,(5-7*u)/6,O/6],[(5*u-5)/(-30),(-15*u+10)/(-30),-5*(7*u-2)/(-30),-(u-1)/2],[O/6,-(-20*u+15)/6,-5*(u-1)/6,-5*(u-1)/2,Z],[O/12,Z,5*O/12,5*O/12,O/12,Z]]
    A=[r+[Z]*(20-len(r))for r in ref];fs=[[v**j for v in cx]for j in range(4)]+[hv,f];av=lambda r,s:dot(r,s)
    A3=[av(r,fs[3])for r in A];dh=(A3[1]-u**4/4-3*f[1])/hv[1];Af=[av(r,f)for r in A];fb=inter([cx[2],cx[4]],[Af[j]/f[j]for j in (2,4)]);hf=(Af[1]-f[1]*pp(fb,cx[1]))/hv[1]
    tar=[cx,[t*t/2 for t in cx],[t**3/3+h for t,h in zip(cx,hv)],[t**4/4+3*ff+dh*h for t,ff,h in zip(cx,f,hv)],f,[ff*pp(fb,t)+hf*h for t,ff,h in zip(cx,f,hv)]]
    for rr,t in zip(fs,tar):check([av(row,rr)-t[i]for i,row in enumerate(A)],'1e-82')
    ps,qs,B,jp,K=polys();ea,wa=local(cx[6],f[6]);la=wa[0]/nz(ea[0]);ga=nz(gf[6]*pp(K,cx[6]));deltas=[(la*ee-ww)/ga for ee,ww in zip(ea,wa)]
    # The first correction is zero by the definition of la, so the grade-five target remains genuinely affine in f.
    check([deltas[0]],'1e-70');deltas[0]=Z;nz(deltas[1]**2+deltas[2]**2);nz(pp(K,H['pole']/s))
    for p,q,bb,I,d in zip(ps,qs,B,jp,deltas):
        h1=-(pp(p,u)+f[1]*pp(q,u))/hv[1];h2=-(pp(I,u)+f[1]*pp(bb,u)+d*gf[1]*pp(K,u))/hv[1]
        E=[pp(p,t)+v*pp(q,t)+h1*hh for t,v,hh in zip(cx,f,hv)]
        W=[pp(I,t)+v*pp(bb,t)+d*gg*pp(K,t)+h2*hh for t,v,gg,hh in zip(cx,f,gf,hv)]
        check(E[:6]+W[:6],'1e-69');fs.append(E);tar.append(W)
    piv=[]
    for i in range(6,20):
        n=min(i+1,9);m=M([v[:n]for v in fs[:n]]);piv.append(nz(m.det()));rw=m.solve(M([[v[i]]for v in tar[:n]])).entries()+[Z]*(20-n);A.append(rw)
    for i,row in enumerate(A):check([av(row,q)-t[i]for q,t in zip(fs,tar)],'1e-67')
    print('literal nine forward inputs on every stage; 7,8,9 physical pivots',*[v.str(7)for v in piv[:3]],'two order-six pole coefficients',*[v.str(9)for v in deltas[1:]])
    A=[[s*v for v in rr]for rr in A];tar=[[s*v for v in rr]for rr in tar];L,Lt=adj(c,b,gf,7)
    def La(q):return [dot(q,r)for r in zip(*A)]
    res=[[x-v for x,v in zip(t,La(q))]for q,t in zip(L,Lt)];check([dot(q,r)for q in fs for r in res],'1e-56');M7=M([q[-7:]for q in L]);nz(M7.det());rows=M7.solve(M(res)).tolist()
    for i,rr in enumerate(rows,13):
        for j,v in enumerate(rr):
            if j<=i:A[i][j]+=v
            else:check([v],'1e-58')
    yy=[O-t for t in c];extra=[bw*gg*y*y for bw,gg,y in zip(b,gf,yy)];V=fs+[[v**6 for v in cx],[t*t*z for t,z in zip(cx,f)],gf];N=M([q[:12]for q in V]);L8=M([q[-8:]for q in L+[extra]]);nz(N.det());nz(L8.det());ob=La(extra);check([dot(q,ob)for q in fs],'1e-61');rw=N.solve(M([[Z]]*9+[[-dot(q,ob)]for q in V[9:]])).entries();uh=L8.solve(M([[Z]]*7+[[O]])).entries()
    for i,coef in enumerate(uh,12):
        for j,qq in enumerate(rw):A[i][j]+=coef*qq
    for i,row in enumerate(A):assert all(v.is_zero()for v in row[i+1:]);check([dot(row,q)-t[i]for q,t in zip(fs,tar)],'1e-56')
    for l,t in zip(L,Lt):check([v-ww for v,ww in zip(La(l),t)],'1e-55')
    check([dot(La(extra),q)for q in V],'1e-55');ell=(Lt[2][2]/b[2]-yy[2]**3/3)/nz(gf[2]);nz(ell)
    print('seven complete physical adjoints and projected bgy²; mark coefficient',ell.str(10),'two actual projection pivots',N.det().str(8),L8.det().str(8));a=A
    return locals()
if __name__=='__main__':h=actual();original(h,12)
