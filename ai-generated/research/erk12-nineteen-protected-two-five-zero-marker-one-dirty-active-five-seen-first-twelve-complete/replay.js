"use strict";
function scan(p){
 let mod=x=>((x%p)+p)%p;function pw(x,n){let v=1;for(x=mod(x);n;n>>=1,x=mod(x*x))if(n&1)v=mod(v*x);return v;}
 const inv=x=>{if(!mod(x))throw Error("nonunit "+x);return pw(x,p-2);},div=(x,y)=>mod(mod(x)*inv(y));
 const trim=f=>{while(f.length>1&&!f.at(-1))f.pop();return f;};
 const add=(...A)=>trim(Array.from({length:Math.max(...A.map(f=>f.length))},(_,i)=>mod(A.reduce((s,f)=>s+(f[i]??0),0))));
 const mul=(f,g)=>{let z=Array(f.length+g.length-1).fill(0);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)z[i+j]=mod(z[i+j]+f[i]*g[j]);return trim(z);};
 const sc=(f,a)=>trim(f.map(x=>mod(x*a))),sub=(f,g)=>add(f,sc(g,-1)),at=(f,x)=>f.reduceRight((s,y)=>mod(s*x+y),0),J=f=>[0,...f.map((a,i)=>div(a,i+1))];
 const poly=xs=>xs.reduce((f,y)=>mul(f,[-y,1]),[1]);const pr=xs=>xs.reduce((a,b)=>mod(a*b),1);
 const Xi=Array.from({length:p},(_,i)=>i).filter(x=>!at([-1,20,-120,300,-330,132],x));
 if(Xi.length!==5||Xi.includes(0)||Xi.includes(1))return null;
 const T0=Object.fromEntries(Xi.map(y=>[y,poly(Xi.filter(z=>z!==y))]));
 const dT=Object.fromEntries(Xi.map(y=>[y,at(T0[y],y)]));
 const b=Object.fromEntries(Xi.map(y=>[y,div(at(J(mul([0,1,-1],T0[y])),1),mod(y*(1-y)*dT[y]))]));
 const W0=a=>mod(-div(mod(pw(a,3)*mod(3*a*a-15*a+20)),12));
 const Wp=mod(-div(4,3));
 function Mt(x,F,unknown){
   const ys=Xi.filter(y=>x!==y),card={};
   for(const y of ys){const f=mul([0,1],poly(ys.filter(z=>z!==y))),g=sc(J(f),inv(at(f,y)));card[y]=Object.fromEntries(Xi.map(z=>[z,at(g,z)]));}
   const S=Object.fromEntries(unknown.map((y,i)=>[y,i]));
   const kz=a=>z=>a===null?1:mod(z-a);
   return (I,K)=>{
     const A=Object.create(null),i=kz(I),k=kz(K);
     for(const y of ys)for(const z of Xi){
       const a=Array(unknown.length).fill(0);
       if(S[y]!==undefined)a[S[y]]++;
       if(S[z]!==undefined)a[S[z]]--;
       const c=mod(div(i(y)*k(z)*card[y][z],dT[z])*div(F[y]??1,F[z]??1));
       if(c){const idx=a.join();A[idx]=mod((A[idx]??0)+c);}
     }
     return A;
   };
 }
 const coeff=(F,a)=>F[a.join()]??0;
 const polyAB=(F,u,v,g)=>{
   const out=Array.from({length:3},()=>[0,0,0]);
   for(let i=0;i<=2;i++)for(let j=0;j<=2;j++){
     const a=[0,0,0];a[u]=i-g[0];a[v]=j-g[1];out[i][j]=coeff(F,a);
   }
   return out.map(trim);
 };
 const bi=(F,st)=>Array.from({length:2},(_,a)=>Array.from({length:2},(_,b)=>trim(Array.from({length:3},(_,c)=>coeff(F,[a-st[0],b-st[1],c-st[2]])))));
 const mp2=(A,B)=>{
   const val=Array.from({length:A.length+B.length-1},()=>[0]);
   for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)val[i+j]=add(val[i+j],mul(A[i],B[j]));
   return val;
 };
 const plus2=(...A)=>Array.from({length:Math.max(...A.map(v=>v.length))},(_,i)=>add(...A.map(v=>v[i]??[0])));
 const ctimes=(A,B)=>A.map(f=>mul(f,B));
 const r21=(F,G0,G1)=>plus2(ctimes(mp2(G1,G1),F[0]),ctimes(mp2(G0,G1),sc(F[1],-1)),ctimes(mp2(G0,G0),F[2]));
 const r22=(F,G)=>{
   const [c,b,a]=F,[f,e,d]=G;
   const v=sub(mul(a,f),mul(c,d)),w=sub(mul(a,e),mul(b,d)),t=sub(mul(b,f),mul(c,e));
   return sub(mul(v,v),mul(w,t));
 };
 const det=M=>{M=M.map(row=>row.slice());let d=1;for(let i=0;i<M.length;i++){let j=i;while(j<M.length&&!M[j][i])j++;if(j===M.length)return 0;if(i!==j){[M[i],M[j]]=[M[j],M[i]];d=mod(-d);}const t=M[i][i];d=mod(d*t);for(let k=i+1;k<M.length;k++){const c=div(M[k][i],t);for(let l=i;l<M.length;l++)M[k][l]=mod(M[k][l]-c*M[i][l]);}}return d;};
 const syl=(F,G,n,m)=>det(Array.from({length:n+m},(_,i)=>Array.from({length:n+m},(_,j)=>i<m?(F[n+i-j]??0):(G[m+i-m-j]??0))));
 const known=(x,F,A,B,C)=>{
    const M=Mt(x,F,[A,B,C]);
    const FA=polyAB(M(B,B),0,2,[1,1]),FB=polyAB(M(A,A),1,2,[1,1]);
    const G=bi(M(A,B),[1,0,1]),H=bi(M(B,A),[0,1,1]);
    const G0=G.map(a=>a[0]),G1=G.map(a=>a[1]),H0=H.map(a=>a[0]),H1=H.map(a=>a[1]);
    const F1=r22(FA,r21(FB,G0,G1)),F2=r22(FA,r21(FB,H0,H1));
    return {F1,F2,FA,FB};
 };

 const unk=(x,F,A,B)=>{
    const M=Mt(x,F,[A,B,x]),k1=M(A,x),k2=M(B,x),j1=M(A,null),j2=M(B,null);
    // In k1, multiply the Laurent equation by X Z. Its X coefficient is D(Z),
    // its constant is -N(Z). Thus the actual X=N/D.
    function lift(f,dx,dz,dr){
      const out=Object.create(null);
      for(const [key,v] of Object.entries(f))if(v){const [a,b,c]=key.split(",").map(Number);out[[a+dx,b+dz,c+dr].join()]=v;}
      return out;
    }
    const k=lift(k1,1,1,0), kc=(a,b)=>coeff(k,[a,b,0]);
    const N=sc([kc(0,0),kc(0,1),kc(0,2)],-1),D=trim([kc(1,0),kc(1,1),kc(1,2)]);
    const v21=lift(k2,1,1,0),v11=lift(j1,1,1,1),v12=lift(j2,1,1,1);
    const pow=(f,n)=>{let t=[1];while(n--)t=mul(t,f);return t;};
    const rat=(M,k,a0)=>{
      let r=[0];
      for(const [key,c] of Object.entries(M))if(c){const [a,b,d]=key.split(",").map(Number);
        if(d!==k)continue;if(a>a0||a<0||b<0)throw Error("rat");
        r=add(r,sc(mul(mul(pow(D,a0-a),pow(N,a)),Array(b).fill(0).concat(1)),c));
      }return r;
    };
    const F1=rat(v21,0,2),F2=sub(mul(rat(v11,1,1),rat(v12,0,2)),mul(rat(v12,1,2),rat(v11,0,1)));
    return {F1,F2,D,N};
 };
 const evalF=xs=>Object.fromEntries(xs.map(([y,W])=>[y,inv(mod(W*b[y]*dT[y]))]));

 const count=[0,0],cert=[1,1],guards=[1,1],leaders=[1,1];
 for(const a of Xi)for(const z of Xi)if(a!==z){
   const f=evalF([[mod(1-a),Wp],[mod(1-z),W0(div(2*z,a))]]);
   for(const x of Xi){
     const ms=Xi.filter(y=>f[y]===undefined&&y!==x);
     if(f[x]!==undefined){
       const {F1,F2,FA,FB}=known(x,f,...ms);
       const g=pr([FA,FB].flatMap(F=>[F[1][0],F[2][0],F[2][1],F[1][2]].map(a=>a??0)));
       if(!g||F1.length!==14||F2.length!==14||F1.slice(0,4).some(Boolean)||F2.slice(0,4).some(Boolean))
          throw Error(JSON.stringify({p,a,z,x,stage:"known x guards",F1,F2,g}));
       const s=syl(F1.slice(4),F2.slice(4),9,9);
       if(!s)throw Error(JSON.stringify({p,a,z,x,stage:"known x determinant"}));
       count[0]++;cert[0]=mod(cert[0]*s);guards[0]=mod(guards[0]*g);
       leaders[0]=mod(leaders[0]*mod(F1[13]*F2[13]));
     }else{
       const {F1,F2,D,N}=unk(x,f,...ms);
       const g=syl(D,N,2,2);
       if(!g||F1.length!==6||F2.length!==10||F1[0]||F2.slice(0,3).some(Boolean))
          throw Error(JSON.stringify({p,a,z,x,stage:"unknown x guards",F1,F2,g}));
       const s=syl(F1.slice(1),F2.slice(3),4,6);
       if(!s)throw Error(JSON.stringify({p,a,z,x,stage:"unknown x determinant"}));
       count[1]++;cert[1]=mod(cert[1]*s);guards[1]=mod(guards[1]*g);
       leaders[1]=mod(leaders[1]*mod(F1[5]*F2[9]));
     }
   }
 }
 return {p,count,cert,guards,leaders};
}
const expected=[[2029,[1113,476],[761,759],[1995,860]],[2753,[775,2677],[970,577],[2509,1298]]];
for(const [p,c,g,l] of expected){const o=scan(p);if(!o||o.count.join()!=="40,60"||o.cert.join()!==c.join()||o.guards.join()!==g.join()||o.leaders.join()!==l.join())throw Error(JSON.stringify(o));console.log(JSON.stringify(o));}
