// Mate at 11: padded dirty-clock resultants in the cubic adjoint field.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const inv=x=>{x=m(x);if(!x)throw Error("zero inverse");return pw(x,p-2);};
 const mul=(u,v)=>{const w=Array(u.length+v.length-1).fill(0);for(let i=0;i<u.length;i++)for(let j=0;j<v.length;j++)w[i+j]=m(w[i+j]+u[i]*v[j]);return w;};
 const add=(...ps)=>Array.from({length:Math.max(...ps.map(a=>a.length))},(_,i)=>m(ps.reduce((s,v)=>s+(v[i]??0),0)));
 const sc=(a,k)=>a.map(v=>m(v*k)),sub=(a,b)=>add(a,sc(b,-1));
 const at=(u,x)=>u.reduceRight((a,b)=>m(a*x+b),0), J=a=>[0,...a.map((v,k)=>m(v*inv(k+1)))];
 const H=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const perms=(arr)=>arr.length===1?[arr]:arr.flatMap((v,i)=>perms(arr.filter(w=>w!==v)).map(r=>[v,...r]));
 const degdet=M=>{let n=[0];for(const ps of perms([0,1,2])){let v=[1],sgn=1;for(let i=0;i<3;i++){v=mul(v,M[i][ps[i]]);for(let j=i+1;j<3;j++)if(ps[i]>ps[j])sgn=-sgn;}n=add(n,sc(v,sgn));}return n;};
 const det=M=>{M=M.map(r=>r.slice());let v=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];v=m(-v);}const h=M[i][i];v=m(v*h);for(let j=i+1;j<M.length;j++){const q=m(M[j][i]*inv(h));for(let t=i;t<M.length;t++)M[j][t]=m(M[j][t]-q*M[i][t]);}}return v;};
 const D=[-1,20,-120,300,-330,132],roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let count=0, good=0, gl=1, xc=1, np=1,bad=[];
 for(const x of roots)for(const b of roots)if(x!==b){
   const pts=roots.filter(v=>v!==x&&v!==b),Y=[b,...pts];
   const Mat=pts.map(y=>[0,1,2].map(k=>[pw(y,k+1),m(-pw(y,k)*m((3+k)*y-(2+k)*b))]));
   const G=degdet(Mat);if(!G[3]){bad.push([x,b,"deg"]);count+=4;continue;}gl=m(gl*G[3]);
   const red=[0,1,2].map(i=>m(-G[i]*inv(G[3]))),gp=[[1,0,0],[0,1,0],[0,0,1]];
   for(let j=3;j<=4;j++){const q=gp[j-1];gp.push([m(q[2]*red[0]),m(q[0]+q[2]*red[1]),m(q[1]+q[2]*red[2])]);}
   const norm=a=>det([0,1,2].map(j=>[0,1,2].map(k=>m(a.reduce((s,v,i)=>s+v*gp[i+j][k],0)))));
   const times=(a,b)=>[0,1,2].map(k=>m(a.reduce((s,v,i)=>s+v*b.reduce((u,w,j)=>u+w*gp[i+j][k],0),0)));
   let R;
   outer:for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
      let r=[0,1,2].map(k=>{const l=(k+1)%3,h=(k+2)%3;return sub(mul(Mat[i][l],Mat[j][h]),mul(Mat[i][h],Mat[j][l]));});
      const q=r.map(norm).find(x=>x!==0); if(q){xc=m(xc*q);R=r;break outer;}
   }
   if(!R){bad.push([x,b,"cross"]);count+=4;continue;}
   const W=Y.map(y=>add(...R.map((a,i)=>sc(a,m(pw(y,i+1)*m((3+i)*y-(2+i)*b))))));

   const lag=Y.map(y=>{const v=mul([0,1],H(Y.filter(z=>z!==y)));return J(sc(v,inv(at(v,y))));});
   const pd=Y.map(y=>sc(H(Y.filter(z=>z!==y)),-1));
   const jY=Y.map(y=>[0,1,2,3].map(k=>add(...Y.map((z,i)=>sc(W[i],m(pd[i][k]*at(lag[i],y)))))));
   const f=(i,j,k)=>[0,1,2,3].map(l=>add(sc(times(times(W[i],W[j]),jY[k][l]),m(Y[j]-Y[i])),sc(times(times(W[i],W[k]),jY[j][l]),m(Y[i]-Y[k])),sc(times(times(W[j],W[k]),jY[i][l]),m(Y[k]-Y[j]))));
   const fs=[f(0,1,2),f(0,1,3),f(0,2,3),f(1,2,3)];
   if(fs.some(v=>v[3].some(Boolean)))throw Error(JSON.stringify({x,b,fs}));
   const res=(u,v)=>{const z=[0,0,0],M=[[u[2],u[1],u[0],z],[z,u[2],u[1],u[0]],[v[2],v[1],v[0],z],[z,v[2],v[1],v[0]]];
     let r=z; for(const ps of perms([0,1,2,3])){let a=[1,0,0],sig=1;for(let i=0;i<4;i++){a=times(a,M[i][ps[i]]);for(let j=i+1;j<4;j++)if(ps[i]>ps[j])sig=-sig;}r=add(r,sc(a,sig));}return r; };
   count++;
   let q=0;
   outer2:for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const v=norm(res(fs[i],fs[j]));if(v){q=v;break outer2;}}
   if(!q)bad.push([x,b,fs]);else{good++;np=m(np*q);}

 }
 return {p,roots,count,good,gl,xc,np,bad};
};
for (const [p,gl,xc,np] of [[1373,1363,1360,7],[653,293,187,120]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.count,r.good,r.gl,r.xc,r.np,r.bad],[20,20,gl,xc,np,[]]);
 console.log(JSON.stringify(r));
}
