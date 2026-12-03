const run=q=>{
function m(x){return (x%q+q)%q;} function pw(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
function inv(x){if(!m(x))throw new Error('unit');return pw(x,q-2);}
function mul(f,g){const z=Array(f.length+g.length-1).fill(0);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)z[i+j]=m(z[i+j]+f[i]*g[j]);return z;}
const at=(f,x)=>f.reduceRight((z,y)=>m(z*x+y),0),H=ys=>ys.reduce((f,y)=>mul(f,[-y,1]),[1]),J=f=>[0,...f.map((y,i)=>m(y*inv(i+1)))];
const roots=Array.from({length:q},(_,x)=>x).filter(x=>!at([-1,20,-120,300,-330,132],x));
if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
let g0=1,g1=1,gu=1,n0=0,n1=0,bad=[];
for(const a of roots)for(const t of roots){
  const x=m(a*inv(t));
  const G=m(6*pw(x,4)-60*pw(x,3)+225*pw(x,2)-360*x+200);
  g0=m(g0*G);n0++;if(!G)bad.push([a,t,'zero']);
  const p=m(2*t), D=mul([0,0,1],H([p,p]));
  const I0=at(J(D),a), I1=at(J([0,...D]),a);
  if(!I0){bad.push([a,t,'unit']);continue;}
  gu=m(gu*I0);
  const S=m(2*I1*inv(I0)-a);
  const g=m((a-S)*at(D,a)-I0);
  g1=m(g1*g);n1++;if(!g)bad.push([a,t,'cofactor']);
}
return {q,roots,g0,g1,gu,n0,n1,bad};
};
for(const [q,g0,g1,gu] of [[653,244,377,482],[1373,370,406,539],[2029,987,1857,245],[2767,2524,1929,1876]]) {
 const r=run(q);
 if(!r||r.n0!==25||r.n1!==25||r.bad.length||[r.g0,r.g1,r.gu].join()!==[g0,g1,gu].join())throw Error(JSON.stringify(r));
 console.log(JSON.stringify(r));
}
