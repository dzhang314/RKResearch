const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);},div=(x,y)=>m(m(x)*inv(y));
 const add=(...Q)=>Array.from({length:Math.max(...Q.map(q=>q.length))},(_,i)=>m(Q.reduce((s,q)=>s+(q[i]??0),0)));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const sc=(q,c)=>q.map(v=>m(v*c)),sub=(q,r)=>add(q,sc(r,-1)),at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),
 J=q=>[0,...q.map((v,k)=>div(v,k+1))],H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]),id=n=>Array.from({length:n},(_,i)=>i);
 const D=[-1,20,-120,300,-330,132],roots=id(p).filter(i=>!at(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 const det=M=>{M=M.map(r=>r.slice());let d=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];d=m(-d);}const h=M[i][i];d=m(d*h);for(let j=i+1;j<M.length;j++){const v=m(M[j][i]*inv(h));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-v*M[i][k]);}}return d;};
 const res=(f,g,n1,n2)=>{const rf=id(n1+1).map(i=>f[n1-i]??0),rg=id(n2+1).map(i=>g[n2-i]??0);return det(id(n1+n2).map(i=>id(n1+n2).map(j=>i<n2?(rf[j-i]??0):(rg[j-(i-n2)]??0))));};
 const Q=roots.map(y=>H(roots.filter(z=>z!==y)));
 let n=[0,0,0],pg=[1,1,1],a1=1,pr=1,pe=1,bad=[];
 for(const x of roots){
  const B=mul([0,0,1],mul(H([x,x]),[-div(x,2),1]));
  const j=Q.map(P=>at(J([0,...P]),x));
  const M=add(...roots.map((y,i)=>sc(Q[i],div(m(at(B,y)*j[i]),m(x*y*at(Q[i],y))))));
  if(M[4]||at(M,x))throw Error("exact interpolation shifts");
  const Dp=[m(M[1]+x*m(M[2]+x*M[3])),m(M[2]+x*M[3]),M[3]];
  const unit=at(M,1);
  if(!unit){bad.push([x,"origin11"]);}else a1=m(a1*unit);
  const g=roots.map((y,i)=>m((1-y)*j[i])), ys=roots.filter(y=>y!==x);
  if(g.some(v=>!v)){bad.push([x,"signed-amplitude",g]);continue;}
  for(const z of ys){const diff=m(2*z-x);if(!diff)bad.push([x,z,"half"]);else pe=m(pe*diff);}
  for(const a of ys)for(const b of ys)if(a!==b){
    const ga=g[roots.indexOf(a)],U=y=>[m(-a*g[roots.indexOf(y)]),g[roots.indexOf(y)]],L=y=>sc([-y,1],m(-a*ga));
    // U(y) = -(a-alpha)g_y, L(y)=a*g_a*(y-alpha).
    const Ub=U(b),Lb=L(b);
    const Dn=m(m(1-a)*m(b*(3*a-2*b))),Nu=m(a*(b-1));
    if(!Dn){bad.push([x,a,b,"ratio"]);continue;} pr=m(pr*Dn);
    const G1=sub(sc(Ub,Dn),sc(Lb,Nu)),r1=res(Dp,G1,2,1);n[0]++;
    if(r1)pg[0]=m(pg[0]*r1);else bad.push([x,a,b,"case1",Dp,G1]);
    const c0=m(a*(b-1)),c1=m(m(a*a)*b+2*m(a*a)+m(a*b*b)-6*m(a*b)+2*m(b*b)),c2=m(m(a*b*b)*(a-1));
    const G2=add(sc(mul(Lb,Lb),c0),sc(mul(Ub,Lb),c1),sc(mul(Ub,Ub),c2));
    const r2=res(Dp,G2,2,2);n[1]++;
    if(r2)pg[1]=m(pg[1]*r2);else bad.push([x,a,b,"case2",Dp,G2]);
    for(const c of ys)if(c!==a&&c!==b){
       const Uc=U(c),Lc=L(c), Bfac=div(c-a,b-a);
       // Rc = a/3 + Bfac*(a/6 + u_b*b*(a/2-b/3)).
       const Rc=[m(div(a,3)+m(Bfac*div(a,6))),m(Bfac*m(b*m(div(a,2)-div(b,3))))];
       const Dc=[m(-div(m(a*Bfac),2)),m(-div(m(a*b*Bfac),2))];
       // g0=(u_c*c+1)/2; g1-a g0=(Rc-a/2)+u_c*c*(c/3-a/2).
       const Rcp=sub(Rc,[div(a,2)]), Cc=m(c*m(div(c,3)-div(a,2)));
       const D0=add(Dc,[div(a,2)]), C0=div(a*c,2), Lbc=mul(Lb,Lc);
       const left=add(sc(Lbc,D0[0]),sc(mul(Ub,Lc),D0[1]),sc(mul(Uc,Lb),C0));
       const right=add(sc(Lbc,Rcp[0]),sc(mul(Ub,Lc),Rcp[1]),sc(mul(Uc,Lb),Cc));
       const G3=sub(sc(mul(left,Ub),b-a),mul(right,add(sc(Ub,a),Lb)));
       const r3=res(Dp,G3,2,3);n[2]++;
       if(r3)pg[2]=m(pg[2]*r3);else bad.push([x,a,b,c,"case3",Dp,G3]);
    }
  }
 }
 return {p,roots,n,pg,a1,pr,pe,nbad:bad.length,bad:bad.slice(0,8)};
};
const expected=[[1373,[679,240,172],672,730,704],[2029,[1919,1982,751],728,113,1940]];
for(const [p,pg,a1,pr,pe] of expected){
 const o=run(p);
 if(!o||o.nbad||o.n.join()!=="60,60,120"||o.pg.join()!==pg.join()||o.a1!==a1||o.pr!==pr||o.pe!==pe)throw Error(JSON.stringify(o));
 console.log(JSON.stringify(o));
}
