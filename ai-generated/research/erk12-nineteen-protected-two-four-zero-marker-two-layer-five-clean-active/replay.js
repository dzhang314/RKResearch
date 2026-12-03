'use strict';
const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);};
 const div=(x,y)=>m(m(x)*inv(y));
 const add=(...Q)=>Array.from({length:Math.max(...Q.map(q=>q.length))},(_,i)=>m(Q.reduce((s,q)=>s+(q[i]??0),0)));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const sc=(q,c)=>q.map(v=>m(v*c)),at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),
 J=q=>[0,...q.map((v,k)=>div(v,k+1))],H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]),id=n=>Array.from({length:n},(_,i)=>i);
 const D=[-1,20,-120,300,-330,132],roots=id(p).filter(i=>!at(D,i));
 if(!D[5]||roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 const Q=roots.map(y=>H(roots.filter(z=>z!==y)));
 const b=Q.map((T,i)=>{
    const y=roots[i];return div(at(J(mul([0,1,-1],T)),1),m(y*(1-y)*at(T,y)));
 });
 if(b.some(x=>!x))return null;
 let n=0,total=1,signal=1,bad=[];
 for(let xi=0;xi<5;xi++){
  const x=roots[xi];
  const B=mul([0,0,1],mul(H([x,x]),[-div(x,2),1]));
  const d=Q.map((T,i)=>div(at(J([0,...T]),x),m(x*roots[i]*at(T,roots[i]))));
  if(d.some(x=>!x))throw Error('nonzero anchored weights');
  const M=add(...Q.map((T,i)=>sc(T,m(at(B,roots[i])*d[i]))));
  if(M[4]||at(M,x))throw Error('M top or known factor');
  const L=[m(M[1]+x*m(M[2]+x*M[3])),m(M[2]+x*M[3]),M[3]];
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j&&i!==xi&&j!==xi){
   const y=roots[i],z=roots[j], a=div(2*(1-z),1-y), WP=div(-4,3),
        WQ=div(-pw(a,3)*m(3*a*a-15*a+20),12);
   const B0=m(b[i]*WP*d[j]),B1=m(b[j]*WQ*d[i]);
   if(!B0||!B1)throw Error('nonzero amplitude guards');
   const f=m(y*B0-z*B1),g=m(B1-B0);
   const R=m(L[0]*g*g-L[1]*g*f+L[2]*f*f);
   n++;if(!R)bad.push([x,y,z,L,f,g]);else total=m(total*R);
   signal=m(signal*(f||g));
  }
 }
 return {p,roots,n,total,signal,bad};
};
for(const [p,total,signal] of [[653,415,436],[1373,251,127],[2029,303,1959],[2753,1439,2338],[2767,1965,1167]]){
 const a=run(p);
 if(!a||a.n!==60||a.bad.length||a.total!==total||a.signal!==signal)throw Error(JSON.stringify(a));
 console.log(JSON.stringify(a));
}
