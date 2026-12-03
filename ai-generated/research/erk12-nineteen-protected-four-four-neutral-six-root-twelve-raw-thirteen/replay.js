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
       const hh=vc=>{
         const v=[S(Ua,inv(a)),S(Ub,inv(b)),vc];
         const cs=Array.from({length:3},(_,j)=>sum(v.map((w,i)=>S(w,lp[i][j]))));
         return new Map([a,b,c,d].map(y=>[y,M(R.get(y),sum([S(cs[0],y*y*inv(2)),S(cs[1],pow(y,3)*inv(3)),S(cs[2],pow(y,4)*inv(4))]))]));
       };
       const H0=hh(Z), h1=hh(O), H1=new Map([a,b,c,d].map(y=>[y,N(h1.get(y),H0.get(y))]));
       const Pic=trip.reduce((r,y)=>m(r*(d-y)),1);
       const pol=hh=>({
          lead:sum(trip.map((y,i)=>S(hh.get(y),lp[i][2]))),
          gap:N(hh.get(d),interp(trip.map(K),trip.map(y=>hh.get(y)),K(d)))
       });
       const F0=pol(H0), F1=pol(H1);
       const H=t=> {
          const vv=N(K(d),t);
          const d0=A(M(vv,F0.gap),S(F0.lead,Pic)),d1=A(M(vv,F1.gap),S(F1.lead,Pic));
          return N(S(M(M(d0,R.get(c)),N(K(c),t)),c),M(d1,L(K(c),t)));
       };
       const g0=H(Z),g1=H(O),g2=H(K(2));
       const B2=S(A(N(g2,S(g1,2)),g0),inv(2)), B1=N(N(g1,g0),B2);
       const qa=Q(B1,B2),qb=Q(g0,B2);
       const z0=[Z,Z],one=[O,Z],tvar=[Z,O],C=x=>[x,Z],kf=x=>C(K(x));
       const add=(f,g)=>[A(f[0],g[0]),A(f[1],g[1])], neg=(f,g)=>[N(f[0],g[0]),N(f[1],g[1])];
       const mul=(f,g)=>{const t=M(f[1],g[1]);return [N(M(f[0],g[0]),M(qb,t)),N(A(M(f[0],g[1]),M(f[1],g[0])),M(qa,t))];};
       const scale=(f,k)=>f.map(x=>S(x,k));
       const norm=f=>A(N(M(f[0],f[0]),M(qa,M(f[0],f[1]))),M(qb,M(f[1],f[1])));
       const dual=f=>[N(f[0],M(qa,f[1])),S(f[1],-1)];
       const div=(f,g)=>mul(f,dual(g)).map(v=>Q(v,norm(g)));
       const evalL=y=>add(mul(kf(m((y-b)*inv(a-b))),mul(C(M(Ua,R.get(a))),neg(tvar,kf(a)))),mul(kf(m((y-a)*inv(b-a))),mul(C(M(Ub,R.get(b))),neg(tvar,kf(b)))));
       for(const y of roots)assert.ok(unit(norm(neg(kf(y),tvar))),"tau collision");
       const SS=y=>div(C(S(V.get(y),-1)),neg(kf(y),tvar)), UU=y=>mul(SS(y),evalL(y)), vv=y=>scale(UU(y),inv(y));
       const sum2=xs=>xs.reduce(add,z0);
       const pInterp=(xs,ys,u)=>sum2(xs.map((a,i)=>mul(ys[i],xs.reduce((r,b,j)=>j===i?r:mul(r,div(neg(u,kf(b)),kf(a-b))),one))));
       function vandSolve(nodes,T){
          return nodes.map(y=>{
             const coeff=hull(nodes.filter(x=>x!==y));
             const yval=inv(at(coeff,y));
             return scale(sum2(coeff.map((c,i)=>scale(T[i],c))),yval);
          });
       }
       const sq=[a,b,c,d], cal2=[],cal3=[];
       function targets(y,i){
          const t=[add(kf(m(y*y*inv(2))),UU(y)),add(kf(m(pow(y,3)*inv(3))),scale(UU(y),m(2*a*inv(3))))];
          if(i===3)t.push(add(kf(m(pow(y,4)*inv(4))),mul(SS(y),pInterp(sq.slice(0,3),cal2.map(v=>v[0]),kf(y)))));
          return t;
       }
       for(let i=0;i<4;i++){
          const y=sq[i], old=sq.slice(0,i), t=targets(y,i), q=vandSolve(old,t);
          const B2o=sum2(old.map((z,j)=>scale(q[j],z*z)));
          const D2o=sum2(old.map((z,j)=>mul(q[j],vv(z))));
          const B3o=sum2(old.map((z,j)=>scale(q[j],pow(z,3))));
          if(i===3){
             const v=neg(D2o,mul(SS(y),pInterp(sq.slice(0,3),cal2.map(w=>w[1]),kf(y))));
             assert.ok(v.every(pz),"linear-contact mismatch");
          } else cal2.push([div(neg(B2o,kf(m(pow(y,4)*inv(4)))),SS(y)),div(D2o,SS(y))]);
          cal3.push(div(neg(B3o,kf(m(pow(y,5)*inv(5)))),SS(y)));
       }
       const Ltau=div(mul(mul(neg(tvar,kf(a)),neg(tvar,kf(b))),C(N(M(Ua,R.get(a)),M(Ub,R.get(b))))),kf(a-b));
       const Ttau=[Ltau,scale(Ltau,m(2*a*inv(3))),pInterp(sq.slice(0,3),cal2.map(r=>r[0]),tvar),pInterp(sq,cal3,tvar)];
       const q=vandSolve(sq,Ttau);
       const d2gate=neg(sum2(q.map((v,j)=>mul(v,vv(sq[j])))),pInterp(sq.slice(0,3),cal2.map(r=>r[1]),tvar));
       assert.ok(unit(norm(d2gate)),"raw lA residual must be a unit");
       ++count;
     } catch(e){bad.push([x,a,b,c,d,e.message,e.val]);}
   }
 }
 assert.equal(count,120);assert.deepEqual(bad,[]);
 console.log(JSON.stringify({p,count,positions:[13],guards:"all units",residualNorm:"all units"}));
}
run(653);
run(2029);
