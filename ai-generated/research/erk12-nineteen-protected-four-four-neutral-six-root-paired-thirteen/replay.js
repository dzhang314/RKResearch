"use strict";
const assert=require("node:assert/strict");
function run(p, expected, expectedGuard) {
  const m=x=>(x%p+p)%p;
  function pw(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
  const iv=x=>{assert.ok(m(x),"nonunit");return pw(x,p-2);};
  const div=(x,y)=>m(m(x)*iv(y)), at=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
  const id=n=>Array.from({length:n},(_,i)=>i);
  const rp=(f,x)=>{const g=Array(f.length+1).fill(0);for(let i=0;i<f.length;i++){g[i]=m(g[i]-x*f[i]);g[i+1]=m(g[i+1]+f[i]);}return g;};
  const int=(f,a)=>at([0,...f.map((z,j)=>div(z,j+1))],a);
  const root=id(p).filter(y=>!at([-1,20,-120,300,-330,132],y));
  assert.ok(m(132));assert.equal(root.length,5);assert.ok(!root.includes(0)&&!root.includes(1));
  const poly=y=>root.filter(z=>z!==y).reduce(rp,[1]);
  const interp=(xs,vs,t)=>m(xs.reduce((total,a,i)=>m(total+m(vs[i]*xs.reduce((r,b,j)=>j===i?r:m(r*div(t-b,a-b)),1))),0));
  function det(M){M=M.map(r=>r.slice());let e=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(i!==k){[M[i],M[k]]=[M[k],M[i]];e=m(-e);}const pivot=M[i][i];e=m(e*pivot);for(let j=i+1;j<M.length;j++){const z=div(M[j][i],pivot);for(let r=i;r<M.length;r++)M[j][r]=m(M[j][r]-z*M[i][r]);}}return e;}
  let product=1,guard=1,count=0,bad=[];
  for(const x of root){
    const S=new Map(root.map(y=>{const j=int([0,...poly(y)],x);guard=m(guard*j);return [y,div(-x*y,j)];}));
    const ys=root.filter(y=>y!==x);
    for(const a of ys)for(const b of ys)if(b!==a)for(const c of ys)if(c!==a&&c!==b){
      const d=ys.find(y=>y!==a&&y!==b&&y!==c);
      const A=div(-a*a,2), B=m(b*b*m(div(b,a)-iv(2)*3));
      const U=y=>m(S.get(y)*interp([a,b],[div(A,S.get(a)),div(B,S.get(b))],y));
      const T0=y=>m(div(y*y,2)+U(y)),T1=y=>m(div(y*y*y,3)+m(div(2*a,3)*U(y)));
      assert.equal(T0(a),0);assert.equal(T1(a),0); assert.equal(T1(b),m(a*T0(b)));
      const cB=div(T1(c)-a*T0(c),b-a), cA=m(T0(c)-cB), bA=T0(b);
      const v=y=>div(U(y),y);
      const Rs=[div(-pw(a,4),4*S.get(a)),div(a*a*bA-div(pw(b,4),4),S.get(b)),div(a*a*cA+b*b*cB-div(pw(c,4),4),S.get(c))];
      const Ds=[0,div(v(a)*bA,S.get(b)),div(v(a)*cA+v(b)*cB,S.get(c))];
      const Y=[a,b,c];
      const tgt=[T0(d),T1(d),m(div(pw(d,4),4)+S.get(d)*interp(Y,Rs,d)),m(S.get(d)*interp(Y,Ds,d))];
      const K=det([[1,1,1,tgt[0]],[a,b,c,tgt[1]],Y.map(y=>m(y*y)).concat(tgt[2]),Y.map(v).concat(tgt[3])]);
      if(!K)bad.push([x,a,b,c,d]);product=m(product*K);++count;
    }
  }
  assert.equal(count,120);assert.deepEqual(bad,[]);
  assert.equal(product,expected);assert.equal(guard,expectedGuard);
  console.log(JSON.stringify({p,root,product,guard,count,bad}));
}
run(653,163,492);
run(1373,960,21);
