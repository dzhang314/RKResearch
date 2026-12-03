"use strict";
// Exact normalized arithmetic in two fully split primes.
const run=p=>{
 const m=x=>(x%p+p)%p, pw=(x,n)=>{let z=1; for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;}, inv=x=>{if(!m(x))throw Error("zero invert");return pw(x,p-2);};
 const pol=(a,b)=>{const o=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]=m(o[i+j]+a[i]*b[j]);return o;};
 const hprod=a=>a.reduce((v,x)=>pol(v,[-x,1]),[1]);
 const scale=(a,k)=>a.map(x=>m(x*k)), add=(...ps)=>Array.from({length:Math.max(...ps.map(a=>a.length))},(_,i)=>m(ps.reduce((s,v)=>s+(v[i]??0),0)));
 const at=(q,x)=>q.reduceRight((v,n)=>m(v*x+n),0), J=q=>[0,...q.map((c,i)=>m(c*inv(i+1)))];
 const det=M=>{M=M.map(r=>r.slice());let v=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];v=m(-v);}const h=M[i][i];v=m(v*h);for(let j=i+1;j<M.length;j++){const q=m(M[j][i]*inv(h));for(let t=i;t<M.length;t++)M[j][t]=m(M[j][t]-q*M[i][t]);}}return v;};
 const res=(f,g)=>det([[f[2]??0,f[1]??0,f[0]??0,0],[0,f[2]??0,f[1]??0,f[0]??0],
 [g[2]??0,g[1]??0,g[0]??0,0],[0,g[2]??0,g[1]??0,g[0]??0]]);
 const D=[-1,20,-120,300,-330,132], roots=Array.from({length:p},(_,i)=>i).filter(i=>at(D,i)===0);
 if(roots.length!==5||roots.includes(0)||roots.includes(1))throw Error("bad split");
 let Kg=1, Ig=1, rp=1, Is=0, Ks=0, Rs=0, dds=0;const bad=[];
 for(const x of roots)for(const pb of roots)if(x!==pb){
   const rs=roots.filter(r=>r!==x), os=rs.filter(r=>r!==pb), t=m(pb*inv(2)), U=inv(t);
   const rawI=at(J(pol([0,1],hprod(rs))),x); if(!rawI)throw Error("I0"); Ig=m(Ig*rawI);Is++;
   const KS=new Map(os.map(a=>[m(a*U),m(at(J(pol([0,1],hprod([...rs.filter(v=>v!==a),pb]))),x)*inv(rawI))]));
   for(const k of KS.values()){Kg=m(Kg*k);Ks++;}
   const O=os.map(a=>m(a*U)), R3=hprod(O), lam=at(R3,1);
   const H2=add([m(-R3[0]),m(-R3[0]-R3[1]),1],[0,0,lam]);
   const T=a=>{const [b,d]=O.filter(c=>c!==a);return [m(a*b*d),m(a*(b*d-b-d))];};
   const Q=(a,b)=>add(scale(H2,2*(a-b)*KS.get(a)*KS.get(b)),scale(pol([2,-1],T(b)),(2-a)*KS.get(a)),scale(pol([2,-1],T(a)),(b-2)*KS.get(b)));
   for(const a of O)for(const b of O)if(a!==b){const d=O.find(v=>v!==a&&v!==b),qa=Q(a,b),qb=Q(a,d),qc=Q(b,d);const rr=res(qa,qb); if(!rr){bad.push([x,pb,a,b,d,qa,qb,qc,res(qa,qc),res(qb,qc)]);}else rp=m(rp*rr);Rs++;if(!qa[2]||!qb[2])dds++;}
 }
 return {p,roots,Ig,Is,Kg,Ks,rp,Rs,dds,bad};
}; for(const [p,expected] of [[479,[361,200,462,4]],[1373,[940,77,160,0]]]) {
 const r=run(p);
 if(r.Is!==20||r.Ks!==60||r.Rs!==120||r.bad.length||[r.Ig,r.Kg,r.rp,r.dds].some((v,i)=>v!==expected[i]))
   throw Error(`unexpected exact receipt at ${p}: ${JSON.stringify(r)}`);
 console.log(JSON.stringify(r));
}
