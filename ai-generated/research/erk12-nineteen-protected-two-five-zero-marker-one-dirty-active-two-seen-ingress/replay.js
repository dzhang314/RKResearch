
const assert = require("node:assert/strict");
for(const [p,maskProduct,momentProduct,clockProduct] of [[2029,1328,66,511],[2753,1934,1920,1990]]) {
  const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
  const inv=x=>{x=m(x);assert(x);return pw(x,p-2);},div=(x,y)=>m(m(x)*inv(y));
  const at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0);
  const J=q=>[0,...q.map((v,k)=>div(v,k+1))];
  const D=[-1,20,-120,300,-330,132],roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));
  assert.equal(roots.length,5); assert(!roots.includes(0)&&!roots.includes(1));
  let n=0,mp=1,rp=1,cp=1;
  for(const a of roots)for(const b of roots)if(a!==b)for(const x of roots) {
    const E=at(J([0,0,-m(a*a*b),m(a*a+2*a*b),m(-2*a-b),1]),x);
    assert(E);mp=m(mp*E);
    const t=div(a,2),z=div(b,t),y=div(x,t),f=[0,m(2*z),m(-2-z),1];
    const v=[0,1,2].map(j=>at(J([...Array(j).fill(0),...f]),y));
    const n0=m(v[1]-v[0]),n1=m(v[2]-v[1]);
    assert(n0);rp=m(rp*n0);
    const r=div(n1,n0),g=[z,z-1,z-2,r,r-1,r-2,r-z];
    assert(g.every(q=>m(q)));
    const U=div(n0,r-1),T=m(v[0]-U),V=div(-m(r*T),U);
    assert(V);cp=m(cp*m(V*g.reduce((a,b)=>m(a*b),1)));
    n++;
  }
  assert.deepEqual([n,mp,rp,cp],[100,maskProduct,momentProduct,clockProduct]);
  console.log({p,n,mp,rp,cp});
}
