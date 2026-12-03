'use strict';
const run=q=>{
 const m=x=>(x%q+q)%q,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,q-2);};
 const div=(x,y)=>m(m(x)*inv(y));
 const add=(...F)=>Array.from({length:Math.max(...F.map(f=>f.length))},(_,i)=>m(F.reduce((s,f)=>s+(f[i]??0),0)));
 const mul=(f,g)=>{const z=Array(f.length+g.length-1).fill(0);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)z[i+j]=m(z[i+j]+f[i]*g[j]);return z;};
 const H=ys=>ys.reduce((f,y)=>mul(f,[-y,1]),[1]),sc=(f,k)=>f.map(a=>m(a*k)),
        at=(f,x)=>f.reduceRight((s,v)=>m(s*x+v),0), J=f=>[0,...f.map((y,i)=>div(y,i+1))], id=n=>Array.from({length:n},(_,i)=>i);
 const D=[-1,20,-120,300,-330,132],roots=id(q).filter(i=>!at(D,i));
 if(!m(132)||roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 const det=M=>{M=M.map(r=>r.slice());let d=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];d=m(-d);}const h=M[i][i];d=m(d*h);for(let j=i+1;j<M.length;j++){const v=m(M[j][i]*inv(h));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-v*M[i][k]);}}return d;};
 const res=(f,g,n1,n2)=>{const rf=id(n1+1).map(i=>f[n1-i]??0),rg=id(n2+1).map(i=>g[n2-i]??0);return det(id(n1+n2).map(i=>id(n1+n2).map(j=>i<n2?(rf[j-i]??0):(rg[j-(i-n2)]??0))));};
 const Ls=id(5).map((u,_,xs)=>{const h=H(xs.filter(v=>v!==u));return sc(h,inv(at(h,u)));});
 let clocks=0,n=0,total1=1,total2=1,total3=1,g0=1,g1=1,bad=[];
 for(const a of roots)for(const b of roots){
  clocks++;
  const a2=m(a*a), b2=m(b*b), a3=m(a2*a), b3=m(b2*b), a4=m(a3*a), b4=m(b3*b);
  g0=m(g0*m(24*a4-120*m(a3*b)+225*m(a2*b2)-180*m(a*b3)+50*b4));
  g1=m(g1*m(2*a4+12*m(a3*b)-105*m(a2*b2)+180*m(a*b3)-90*b4));
  const rem=[0,...roots.filter(c=>c!==b)];
 for(let i=0;i<3;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<5;k++){
  n++;
  const sel=[rem[i],rem[j],rem[k]], P=H(sel),P0=P[0];
  const E=(p,s)=>{
   const t=div(p,2), G=H([t,p,s]);
   const I0=at(J(G),a),I1=at(J([0,...G]),a),I2=at(J([0,0,...G]),a);
   const M=at(J(mul(H([p,s]),P)),a);
   return m(I2*m(t*M+P0*I0)-P0*I1*I1);
  };
  const db=mul([0,0,1],H([b,b]));
  const J0=at(J(db),a),J1=at(J([0,...db]),a);
  if(!J0){bad.push([a,b,sel,'centroid unit']);}else{
     const s=m(div(2*J1,J0)-a),c=E(b,s);
     if(!c)bad.push([a,b,sel,'p=b',s]);else total1=m(total1*c);
     total3=m(total3*J0);
  }
  // 60·[(a+b) J D(a)−2 J(XD)(a)]/a^3 expressed in p.
  const C=[m(a*a*(12*b-8*a)),m(a*(18*a-30*b)),m(20*b-10*a)];
  const Ep=add(...Ls.map((f,u)=>sc(f,E(u,b))));
  const R=res(C,Ep,2,4);
  if(!R)bad.push([a,b,sel,'s=b',C,Ep]);else total2=m(total2*R);
 }}
 return {q,roots,clocks,n,g0,g1,total1,total2,total3,bad};
};
for(const [q,g0,g1,e1,e2,j] of [[479,271,77,371,71,220],[653,271,356,168,18,249],[1373,1238,179,185,230,953]]){
 const r=run(q);
 if(!r||r.clocks!==25||r.n!==250||r.bad.length||
    [r.g0,r.g1,r.total1,r.total2,r.total3].join()!==[g0,g1,e1,e2,j].join()) throw Error(JSON.stringify(r));
 console.log(JSON.stringify(r));
}
