"use strict";
// Exact arithmetic in the monic quadratic quotient; no root enumeration.
const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const inv=x=>{x=m(x);if(!x)throw Error("zero invert");return pw(x,p-2);};
 const mul=(u,v)=>{let w=Array(u.length+v.length-1).fill(0);for(let i=0;i<u.length;i++)for(let j=0;j<v.length;j++)w[i+j]=m(w[i+j]+u[i]*v[j]);return w;};
 const add=(...ps)=>Array.from({length:Math.max(...ps.map(a=>a.length))},(_,i)=>m(ps.reduce((s,v)=>s+(v[i]??0),0)));
 const sc=(a,k)=>a.map(v=>m(v*k)); const at=(u,x)=>u.reduceRight((a,b)=>m(a*x+b),0), J=a=>[0,...a.map((v,k)=>m(v*inv(k+1)))];
 const H=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const D=[-1,20,-120,300,-330,132], roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));
 if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0, prod=1, denProd=1, resProd=1, good=0, statuses={deg:0,ud:0,min:0,disc:0,ok:0},invalid=[];
 for(const x of roots)for(const pp of roots)if(x!==pp){
   const all=roots.filter(y=>y!==x), os=all.filter(y=>y!==pp), t=m(pp*inv(2)), ti=inv(t), O=os.map(a=>m(a*ti));
   const I=at(J(mul([0,1],H(all))),x);
   if(!I)throw Error("I0");
   const K=new Map(os.map(a=>[m(a*ti),m(at(J(mul([0,1],H([...all.filter(v=>v!==a),pp]))),x)*inv(I))]));
   if([...K.values()].some(v=>!v))throw Error("K");
   const R3=H(O), lam=at(R3,1), H2=add([-R3[0],-R3[0]-R3[1],1],[0,0,lam]);
   if(!lam) statuses.disc++;
   const T=a=>{const [b,d]=O.filter(x=>x!==a);return [m(a*b*d),m(a*(b*d-b-d))];};
   for(const A of O)for(const B of O) if(A!==B){
      const Q=add(sc(H2,2*(A-B)*K.get(A)*K.get(B)),sc(mul([2,-1],T(B)),(2-A)*K.get(A)),sc(mul([2,-1],T(A)),(B-2)*K.get(B)));
      const a=m(1-t*A),b=m(1-t*B), [c,d]=all.filter(y=>y!==m(A*t)&&y!==m(B*t)).map(y=>m(1-y));
      const y=[a,c,d];
      if(!Q[2]){ statuses.deg++; for(let j=0;j<3;j++){n++; invalid.push([x,pp,A,B,j,"deg"]);}continue;}
      const L=m(-Q[1]*inv(Q[2])), D0=m(-Q[0]*inv(Q[2]));
      const Z=[0,1], elm=x=>[m(x),0], aadd=(u,v)=>[m(u[0]+v[0]),m(u[1]+v[1])], asub=(u,v)=>[m(u[0]-v[0]),m(u[1]-v[1])], ascale=(u,k)=>[m(u[0]*k),m(u[1]*k)];
      const amul=(u,v)=>[m(u[0]*v[0]+m(u[1]*v[1])*D0),m(u[0]*v[1]+u[1]*v[0]+m(u[1]*v[1])*L)];
      const aeva=v=>v.reduceRight((a,b)=>aadd(amul(a,Z),elm(b)),elm(0));
      const cm=u=>[m(u[0]+u[1]*L),m(-u[1])];
      const norm=u=>amul(cm(u),u)[0];
      const U=aeva(mul([2,-1],T(A))), V=ascale(aeva(H2),2*K.get(A)), den=asub(V,U), num=asub(ascale(V,A),ascale(U,2));
      for(let j=0;j<3;j++){
        n++;
        // Homogeneous delta: d1 * delta = d0. This is only used after
        // proving the v-block reconstruction denominator is a unit where relevant.
        const opt=j===2?[asub(den,ascale(num,t)),den]:[asub(elm(1),ascale(j===0?elm(1):Z,t)),elm(1)];
        if(j===2){const z=norm(den);if(!z){statuses.ud++;invalid.push([x,pp,A,B,j,"ud"]);continue;} prod=m(prod*z);denProd=m(denProd*z);}
        const [d0,d1]=opt;
        const M=(u,k)=>{const a=m(u*(u-b)), dy=asub(ascale(d1,u),d0),bb=ascale(dy,2*(2*u-b));return k===0?[elm(a),ascale(bb,-1)]:[elm(u*a),ascale(aadd(ascale(bb,u),ascale(dy,a)),-1)];};
        const pm=(a,b)=>{let r=[elm(0),elm(0),elm(0)];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=aadd(r[i+j],amul(a[i],b[j]));return r;};
        const cross=(u,v)=>pm(M(u,0),M(v,1)).map((w,i)=>asub(w,pm(M(u,1),M(v,0))[i]));
        const minors=[cross(y[0],y[1]),cross(y[0],y[2]),cross(y[1],y[2])];
        const z0=elm(0), one=elm(1);
        const perms=(arr)=>arr.length===1?[arr]:arr.flatMap((v,i)=>perms(arr.filter(w=>w!==v)).map(r=>[v,...r]));
        const R=(f,g)=>{const z=[[f[2],f[1],f[0],z0],[z0,f[2],f[1],f[0]],[g[2],g[1],g[0],z0],[z0,g[2],g[1],g[0]]];let n=z0;for(const pp of perms([0,1,2,3])){let t=one;for(let i=0;i<4;i++){let u=z[i][pp[i]];for(let j=i+1;j<4;j++)if(pp[i]>pp[j])u=ascale(u,-1); t=amul(t,u);} n=aadd(n,t);}return n;};
        let ns=[norm(R(minors[0],minors[1])),norm(R(minors[0],minors[2])),norm(R(minors[1],minors[2]))];
        const r=ns.find(x=>x!==0);
        if(r){good++;statuses.ok++; prod=m(prod*r);resProd=m(resProd*r);}
        else {statuses.min++;invalid.push([x,pp,A,B,j,"min"]);}
      }
   }
 }
 return {p,n,good,prod,denProd,resProd,statuses,invalid:invalid.slice(0,35)};
}; for(const [p,e] of [[1373,[295,847,498]],[653,[194,195,510]]]) {
 const r=run(p);
 if(!r||r.n!==360||r.good!==360||r.invalid.length||r.statuses.disc||[r.prod,r.denProd,r.resProd].some((x,i)=>x!==e[i])) throw Error(`bad exact receipt at ${p}: ${JSON.stringify(r)}`);
 console.log(JSON.stringify(r));
}
