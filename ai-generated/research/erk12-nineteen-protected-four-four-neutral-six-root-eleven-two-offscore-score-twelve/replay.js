"use strict";
const assert=require("node:assert/strict");
for(const [p,expected,expectedGuards] of [[653,56,477],[1373,723,529]]){
 const m=x=>(x%p+p)%p;
 function pow(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const inv=x=>{assert.ok(m(x));return pow(x,p-2);}, ev=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>m((a[i]||0)+(b[i]||0)));
 const sc=(a,b)=>a.map(x=>m(x*b));
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=m(r[i+j]+a[i]*b[j]);return r;};
 const hull=xs=>xs.reduce((a,x)=>mul(a,[-x,1]),[1]), J=f=>[0,...f.map((a,i)=>m(a*inv(i+1)))];
 const X=Array.from({length:p},(_,i)=>i).filter(i=>!ev([-1,20,-120,300,-330,132],i));
 assert.equal(X.length,5);assert.ok(!X.includes(0)&&!X.includes(1));
 function det(M){M=M.map(r=>r.slice());let e=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(i!==k){[M[i],M[k]]=[M[k],M[i]];e=m(-e);}const pv=M[i][i];e=m(e*pv);for(let j=i+1;j<M.length;j++){const z=m(M[j][i]*inv(pv));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-z*M[i][k]);}}return e;}
 const res=(f,g)=>det(Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>((i<3?f[3-j+i]:g[3-j+i-3])||0))));
 const divlin=(f,e)=>{const h=[f[0]];for(let j=1;j<4;j++)h.push(m(f[j]-m(e*h[j-1])));assert.equal(f[4],m(e*h[3]));return h;};
 let n=0,prod=1,gr=1,bad=[];
 for(const x of X){
  const ys=X.filter(y=>y!==x), H=ys.map(y=>hull(ys.filter(v=>v!==y))), sh=ys.map((y,i)=>ev(H[i],y));
  const Jl=ys.map((y,i)=>sc(J([0,...H[i]]),inv(m(y*sh[i]))));
  const T=ys.map(y=>Jl.map(f=>ev(f,y)));
  for(let e=0;e<4;e++){
    const Ay=T.map(r=>r[e]); gr=m(gr*Ay.reduce((r,y)=>m(r*y),1));
    if(Ay.includes(0)){bad.push([x,ys[e],"zero J"]);continue;}
    const g=[0,1].map(k=>{let f=[0];for(let i=0;i<4;i++)for(let j=0;j<4;j++){
      const num=mul([1,ys[i]],ys.filter((_,u)=>u!==j).reduce((w,y)=>mul(w,[1,y]),[1]));
      const s=m(m(pow(ys[i],k)*inv(sh[i]))*m(T[i][j]*m(Ay[j]*inv(Ay[i]))));
      f=add(f,sc(num,s));
    }return f;});
    const e0=res(divlin(g[0],ys[e]),divlin(g[1],ys[e])); if(!e0)bad.push([x,ys[e],"res",g]); ++n;prod=m(prod*e0);
  }
 }
 assert.equal(n,20);assert.equal(prod,expected);assert.equal(gr,expectedGuards);assert.deepEqual(bad,[]);
 console.log(JSON.stringify({p,n,prod,gr}));
}
