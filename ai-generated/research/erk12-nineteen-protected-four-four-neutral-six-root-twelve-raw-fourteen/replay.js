"use strict";
const assert=require("node:assert/strict");
function run(p) {
 const m=x=>(x%p+p)%p, arr=n=>Array(n).fill(0);
 function pow(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const inv=x=>{assert.ok(m(x),"scalar unit");return pow(x,p-2);};
 const pc=f=>{f=f.map(m);while(f.length>1&&!f.at(-1))f.pop();return f;};
 const pz=f=>f.length===1&&!f[0], pa=(f,g)=>pc(arr(Math.max(f.length,g.length)).map((_,i)=>(f[i]||0)+(g[i]||0)));
 const ps=(f,k)=>pc(f.map(v=>m(v*k))), pm=(f,g)=>{const r=arr(f.length+g.length-1);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)r[i+j]=m(r[i+j]+f[i]*g[j]);return pc(r);};
 const pn=(f,g)=>pa(f,ps(g,-1));
 function dm(f,g){assert.ok(!pz(g));const q=arr(Math.max(1,f.length-g.length+1));let r=f.slice();while(!pz(r)&&r.length>=g.length){const d=r.length-g.length,k=m(r.at(-1)*inv(g.at(-1)));q[d]=k;for(let j=0;j<g.length;j++)r[j+d]=m(r[j+d]-k*g[j]);r=pc(r);}return [pc(q),r];}
 const pg=(f,g)=>{while(!pz(g)){let [_,r]=dm(f,g);f=g;g=r;}return pz(f)?f:ps(f,inv(f.at(-1)));};
 const hull=ys=>ys.reduce((f,y)=>pm(f,pc([-y,1])),[1]), at=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>!at([-1,20,-120,300,-330,132],i));
 assert.ok(m(132));assert.equal(roots.length,5);assert.ok(!roots.includes(0)&&!roots.includes(1));
 const ms=Array(7);ms[6]=[1];for(let j=5;j>=1;j--)ms[j]=pm(ms[j+1],[1,m(-inv(j+1))]);
 let bad=[],count=0;
 for(const x of roots){
   const xs=roots.map(y=>m(y*inv(x))), T=hull(xs);
   const e0=T.reduce((r,c,j)=>pa(r,ps(ms[j+1],c)),[0]);
   assert.equal(e0[0],0);const E=pc(e0.slice(1));assert.equal(E.length,5);
   const reduce=f=>dm(f,E)[1], A=(x,y)=>pa(x,y), N=(x,y)=>pn(x,y), M=(x,y)=>reduce(pm(x,y)), S=(x,y)=>ps(x,m(y)), K=x=>[m(x)], Z=[0], O=[1];
   const unit=x=>pg(E,x).length===1;
   function reciprocal(x){
     if(!unit(x)){const e=new Error("nonunit");e.val=x;throw e;}
     let r=E,s=x,t=Z,u=O;
     while(!pz(s)){const [q,w]=dm(r,s);[r,s]=[s,w];[t,u]=[u,N(t,M(q,u))];}
     return S(t,inv(r[0]));
   }
   const Q=(x,y)=>M(x,reciprocal(y)), power=(x,n)=>{let r=O;for(let i=0;i<n;i++)r=M(r,x);return r;};
   const sum=xs=>xs.reduce(A,Z);
   const interp=(xs,vals,u)=>sum(xs.map((a,i)=>M(vals[i],xs.reduce((r,b,j)=>j===i?r:M(r,Q(N(u,b),N(a,b))),O))));
   const R=new Map(roots.map(y=>{const a=m(y*inv(x));return [y,S(hull(xs.filter(y0=>y0!==a)).reduce((r,c,j)=>pa(r,ps(ms[j+1],c)),Z),inv(a))];}));
   const V=new Map(roots.map(y=>[y,unit(R.get(y))?reciprocal(R.get(y)):null]));
   const ys=roots.filter(y=>y!==x);
   for(const a of ys)for(const b of ys)if(b!==a)for(const c of ys)if(c!==a&&c!==b){
     const d=ys.find(y=>y!==a&&y!==b&&y!==c);
     try {
       for(const y of roots)assert.ok(V.get(y),"nonunit R");
       const Ua=K(-a*a*inv(2)),Ub=K(b*b*m(b*inv(a)-3*inv(2)));
       const L=(y,t)=>interp([K(a),K(b)],[M(M(Ua,R.get(a)),N(t,K(a))),M(M(Ub,R.get(b)),N(t,K(b)))],y);

       const trip=[a,b,c];
       const lp=trip.map((u,i)=>{const [v,w]=trip.filter(t=>t!==u);const den=inv(m((u-v)*(u-w)));return [m(v*w*den),m(-(v+w)*den),den];});
       const kk=vc=>{
         const v=[S(Ua,inv(a)),S(Ub,inv(b)),vc];
         const cc=Array.from({length:3},(_,j)=>sum(v.map((w,i)=>S(w,lp[i][j]))));
         return sum(trip.map((y,i)=>{
           const [u,v]=trip.filter(w=>w!==y), wt=inv(m((y-u)*(y-v)));
           const f=sum([S(cc[0],y*y*inv(2)),S(cc[1],pow(y,3)*inv(3)),S(cc[2],pow(y,4)*inv(4))]);
           return S(M(R.get(y),f),wt);
         }));
       };
       const k0=kk(Z),k1=N(kk(O),k0);
       const H=t=>N(S(M(M(k0,R.get(c)),N(K(c),t)),c),M(k1,L(K(c),t)));
       const e=H(Z),f=N(H(O),e), tau=Q(S(e,-1),f);
       for(const y of roots)assert.ok(unit(N(K(y),tau)),"tau residue must not meet scores");
       const WT=y=>Q(S(V.get(y),-1),N(K(y),tau));
       const U=y=>M(WT(y),L(K(y),tau));
       const t0=y=>A(K(y*y*inv(2)),U(y)), t1=y=>A(K(pow(y,3)*inv(3)),S(U(y),m(2*a*inv(3))));
       const bA=t0(b), cB=S(N(t1(c),S(t0(c),a)),inv(b-a)), cA=N(t0(c),cB);
       const cal2=[Z,S(bA,a*a),A(S(cA,a*a),S(cB,b*b))]
         .map((v,i)=>Q(N(v,K(pow(trip[i],4)*inv(4))),WT(trip[i])));
       const cal3=[Z,S(bA,pow(a,3)),A(S(cA,pow(a,3)),S(cB,pow(b,3)))]
         .map((v,i)=>Q(N(v,K(pow(trip[i],5)*inv(5))),WT(trip[i])));
       const mom3=(t0,t1,t2)=>A(N(S(t2,m(a+b+c)),S(t1,m(a*b+a*c+b*c))),S(t0,m(a*b*c)));
       const lt=L(tau,tau), tau2=interp(trip.map(K),cal2,tau);
       const tau3=mom3(lt,S(lt,m(2*a*inv(3))),tau2);
       const d2=A(K(pow(d,4)*inv(4)),M(WT(d),interp(trip.map(K),cal2,K(d))));
       const d3=mom3(t0(d),t1(d),d2);
       const actual=A(K(pow(d,5)*inv(5)),M(WT(d),interp(trip.map(K).concat([tau]),cal3.concat([tau3]),K(d))));
       const residual=N(d3,actual);
       assert.ok(unit(residual),"second residual must be a unit");
       ++count;
     } catch(e){bad.push([x,a,b,c,d,e.message,e.val]);}
   }
 }
 assert.equal(count,120);assert.deepEqual(bad,[]);
 console.log(JSON.stringify({p,count,positions:[14],guards:"all units",residual:"all units"}));
}
run(653);
