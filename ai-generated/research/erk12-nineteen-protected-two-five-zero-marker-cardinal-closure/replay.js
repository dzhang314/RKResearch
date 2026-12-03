// Exact split-prime cardinal arithmetic; no floating point roots.
"use strict";
const run=p=>{
const m=x=>(x%p+p)%p,pow=(x,n)=>{let z=1; x=m(x);for(;n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;},inv=x=>{if(!m(x))throw Error("nonunit");return pow(x,p-2);};
const F=[0,-1,20,-120,300,-330,132], D=F.slice(1);
const ev=(P,x)=>P.reduceRight((v,c)=>m(v*x+c),0),pr=P=>[0,...P.map((c,i)=>m(c*inv(i+1)))],times=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=m(c[i+j]+a[i]*b[j]);return c;};
const div=(P,a)=>{const v=Array(P.length-1).fill(0);v[v.length-1]=m(P.at(-1));for(let i=v.length-2;i>=0;i--)v[i]=m(P[i+1]+a*v[i+1]);if(m(P[0]+a*v[0]))throw Error("remainder");return v;};
const roots=Array.from({length:p},(_,i)=>i).filter(i=>!ev(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))throw Error("bad splitting");
const JF=pr(F);let guards=1,product=1,n=0,eq=0,ptwo=1,first=1,first0=1;
for(const a of roots){
 const K=pr(div(F,a));for(const x of roots){const z=ev(K,x);if(!z)throw Error("first "+[a,x]);first=m(first*z);} const L=times([1,-1],div(F,a)), JL=pr(L),u=ev(JF,a);if(!u)throw Error("JF bad");guards=m(guards*u);
 for(const x of roots)for(const y of roots)if(x!==y&&x!==a){const v=m(ev(JF,x)*ev(JL,y)-ev(JF,y)*ev(JL,x));if(!v)throw Error("gate zero "+[a,x,y]);product=m(product*v);n++;if(y===a){eq++;ptwo=m(ptwo*v);}}
}
for(const x of roots){let z=ev(pr(div(F,0)),x);if(!z)throw Error("first origin");first0=m(first0*z);}return {p,roots,n,eq,guards,product,ptwo,first,first0};
}; for(const [p,expected] of [[479,[418,89,109,283,93]],[1373,[308,751,76,1066,690]]]) {
 const r=run(p);
 const got=[r.guards,r.product,r.ptwo,r.first,r.first0];
 if(r.n!==80||r.eq!==20||got.some((v,i)=>v!==expected[i]))throw Error(`unexpected exact receipt at ${p}: ${JSON.stringify(r)}`);
 console.log(JSON.stringify(r));
}
