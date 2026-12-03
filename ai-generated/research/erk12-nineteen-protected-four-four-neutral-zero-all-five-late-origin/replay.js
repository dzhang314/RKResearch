"use strict";
const assert=require("node:assert/strict");
function run(mod, expected) {
 const m=x=>(x%mod+mod)%mod,arr=(n)=>Array(n).fill(0);
 function pw(x,n){let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;}
 const inv=x=>{if(!m(x))throw Error("unit");return pw(x,mod-2);};
 const dr=f=>{f=f.map(m);while(f.length>1 && !f.at(-1))f.pop();return f;};
 const zero=f=>f.length===1&&!f[0],add=(f,g)=>dr(arr(Math.max(f.length,g.length)).map((_,i)=>(f[i]||0)+(g[i]||0)));
 const sc=(f,k)=>dr(f.map(x=>m(x*k))), sub=(f,g)=>add(f,sc(g,-1));
 const mul=(f,g)=>{const v=arr(f.length+g.length-1);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)v[i+j]=m(v[i+j]+f[i]*g[j]);return dr(v);};
 const mul3=(f,g,h)=>mul(mul(f,g),h), at=(f,x)=>f.reduceRight((z,a)=>m(z*x+a),0);
 const dm=(f,g)=>{if(zero(g))throw Error("div zero");let q=arr(Math.max(1,f.length-g.length+1)),r=f.slice();while(!zero(r)&&r.length>=g.length){let k=r.length-g.length,z=m(r.at(-1)*inv(g.at(-1)));q[k]=z;for(let j=0;j<g.length;j++)r[k+j]=m(r[k+j]-z*g[j]);r=dr(r);}return [dr(q),r];};
 const gcd=(f,g)=>{while(!zero(g)){let [,r]=dm(f,g);f=g;g=r;}return zero(f)?f:sc(f,inv(f.at(-1)));};
 const H=xs=>xs.reduce((z,a)=>mul(z,dr([-a,1])),[1]);
 const roots=Array.from({length:mod},(_,a)=>a).filter(a=>!at([-1,20,-120,300,-330,132],a));
 assert.ok(m(132));assert.equal(roots.length,5);assert.ok(!roots.includes(0));

 const det=(M)=>{
  if(M.length===1)return M[0][0];
  return M[0].reduce((r,p,j)=>add(r,sc(mul(p,det(M.slice(1).map(z=>z.filter((_,i)=>i!==j)))),j%2?-1:1)),[0]);
 };
 const ms=Array(7);ms[6]=[1];for(let j=5;j>=1;j--)ms[j]=mul(ms[j+1],[1,m(-inv(j+1))]);
 let count=0,prods=[1,1];
 for(const x of roots)for(const a of roots){
   const h=H(roots.map(t=>m(t*inv(x)))),delta=m(a*inv(x));
   const E=h.reduce((p,c,j)=>add(p,sc(ms[j+1],c)),[0]);
   assert.equal(E[0],0);
   const en=dr(E.slice(1));assert.equal(en.length,5);
   const G=det([1,2,3,4].map(j=>[ms[j],ms[j+1],ms[j+2],[m(pw(delta,j+1)*inv(j+1))]]));
   assert.equal(G.length,10);
   assert.deepEqual(gcd(en,G),[1]); ++count;
   prods[0]=m(prods[0]*en.at(-1)); prods[1]=m(prods[1]*G.at(-1));
 }
 assert.equal(count,25);assert.deepEqual(prods,expected);
 console.log(JSON.stringify({mod,roots,count,prods}));
}
run(653,[585,609]);
run(1373,[35,390]);
