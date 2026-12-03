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
 const xpow=(a,n)=>pw(a,n), D=a=>sc(dr([m(a*a),m(-2*a),1]),m(a*a));
 const J=a=>dr([m(xpow(a,5)*inv(5)),m(-xpow(a,4)*inv(2)),m(xpow(a,3)*inv(3))]);
 const U=a=>dr([m(xpow(a,6)*inv(30)),m(-xpow(a,5)*inv(10)),m(xpow(a,4)*inv(12))]);
 const V=(r,a)=>sub(dr([m(xpow(a,6)*inv(6)),m(-2*xpow(a,5)*inv(5)),m(xpow(a,4)*inv(4))]),sc(J(a),r));
 const H=xs=>xs.reduce((z,a)=>mul(z,dr([-a,1])),[1]);
 const int=f=>[0,...f.map((a,i)=>m(a*inv(i+1)))];
 const lamb=(xs,i,a)=>m(xs.reduce((z,s,j)=>j===i?z:m(z*m((a-s)*inv(xs[i]-s))),1));
 const roots=Array.from({length:mod},(_,a)=>a).filter(a=>!at([-1,20,-120,300,-330,132],a));
 assert.ok(m(132));assert.equal(roots.length,5);assert.ok(!roots.includes(0));


const ms=Array(7);ms[6]=[1];for(let j=5;j>=1;j--)ms[j]=mul(ms[j+1],[1,m(-inv(j+1))]);

let n=0,products=[1,1],bad=[];
for(const x of roots){
  const yn=roots.map(y=>m(y*inv(x))),T=H(yn);
  const E=T.reduce((r,c,j)=>add(r,sc(ms[j+1],c)),[0]);
  assert.equal(E[0],0);
  const en=dr(E.slice(1));assert.equal(en.length,5);
  const R=y=>{let yy=m(y*inv(x));return sc(H(yn.filter(t=>t!==yy)).reduce((r,k,j)=>add(r,sc(ms[j+1],k)),[0]),inv(yy));};
  for(const a of roots)if(a!==x)for(const b of roots)if(b!==x&&b!==a)
  for(const c of roots)if(c!==x&&c!==a&&c!==b){
    const Xa=sc(R(a),m(pw(a,3)*m(2*b-a))), Xb=sc(R(b),m(pw(b,3)*m(2*a-b)));
    const q=add(sc(R(c),m(c*c*m(-3*c*c+4*m((a+b)*c)-6*a*b))),
                add(sc(Xa,m((c-b)*inv(a-b))),sc(Xb,m((c-a)*inv(b-a)))));
    const g=gcd(en,q);if(g.length>1)bad.push([x,a,b,c,g]);++n;
    products[0]=m(products[0]*en.at(-1));products[1]=m(products[1]*q.at(-1));
  }
}
assert.equal(n,120);assert.deepEqual(bad,[]);assert.deepEqual(products,expected);
console.log(JSON.stringify({mod,roots,n,products,bad}));
}
run(653,[589,145]);
run(1373,[482,121]);
