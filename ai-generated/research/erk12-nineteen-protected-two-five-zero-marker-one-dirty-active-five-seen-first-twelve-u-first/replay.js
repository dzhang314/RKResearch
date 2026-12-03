"use strict";
function run(p){
 let md=x=>((x%p)+p)%p, pw=(x,n)=>{let v=1;for(x=md(x);n;n>>=1,x=md(x*x))if(n&1)v=md(v*x);return v;};
 let inv=x=>{if(!md(x))throw Error("zero denominator");return pw(x,p-2);},div=(x,y)=>md(md(x)*inv(y));
 let add=(...A)=>Array.from({length:Math.max(...A.map(f=>f.length))},(_,i)=>md(A.reduce((s,f)=>s+(f[i]??0),0)));
 let mul=(f,g)=>{const z=Array(f.length+g.length-1).fill(0);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)z[i+j]=md(z[i+j]+f[i]*g[j]);return z;};
 let sc=(f,a)=>f.map(x=>md(x*a)),at=(f,x)=>f.reduceRight((s,y)=>md(s*x+y),0),J=f=>[0,...f.map((a,i)=>div(a,i+1))];
 let T=A=>A.reduce((f,a)=>mul(f,[-a,1]),[1]);let prod=A=>A.reduce((s,v)=>md(s*v),1);
 const Xi=Array.from({length:p},(_,i)=>i).filter(x=>!at([-1,20,-120,300,-330,132],x));
 if(Xi.length!==5||Xi.includes(0)||Xi.includes(1))return null;
 const dT=Object.fromEntries(Xi.map(y=>[y,at(T(Xi.filter(z=>z!==y)),y)]));
 const b=Object.fromEntries(Xi.map(y=>[y,div(at(J(mul([0,1,-1],T(Xi.filter(z=>z!==y)))),1),md(y*(1-y)*dT[y]))]));
 const D=a=>div(md(pw(a,2)*(a-1)*(3*a-7)),3),W0=a=>md(-div(md(pw(a,3)*md(3*a*a-15*a+20)),12));
 const Wp=md(-div(4,3));let Wq,We,a,c;
 const L=z=>md(-div(md((z-2)*(3*a-8)),md(3*a*a-15*a+20)));
 function wr(q,e,pp){
   a=div(2*q,pp);c=div(2*e,pp); Wq=W0(a);
   const M2=div(pw(c,3),3),M3=div(pw(c,4),4),M4=div(pw(c,5)-W0(c),5);
   const C0=md(M4-div(10*M3,3)+div(7*M2,3)-div(md((2*M2-M3)*Wp),4)-L(c)*W0(c));
   const Wz=div(md(5*pw(a,2)*pw(a-2,2)),4);
   const Cz=md(-(div(1,5)+L(c))*Wz+div(md(Wp*pw(a,2)*(2-a)),4)+Wq-D(a));
   if(!Cz)return null;
   We=md(W0(c)-div(md(C0*Wz),Cz));
   return [Wq,We,Cz];
 }
 const det=M=>{M=M.map(row=>row.slice());let d=1;for(let i=0;i<M.length;i++){let j=i;while(j<M.length&&!M[j][i])j++;if(j===M.length)return 0;if(i!==j){[M[i],M[j]]=[M[j],M[i]];d=md(-d);}const t=M[i][i];d=md(d*t);for(let k=i+1;k<M.length;k++){const c=div(M[k][i],t);for(let l=i;l<M.length;l++)M[k][l]=md(M[k][l]-c*M[i][l]);}}return d;};
 const syl=(F,G,n,m)=>det(Array.from({length:n+m},(_,i)=>Array.from({length:n+m},(_,j)=>i<m?(F[n+i-j]??0):(G[m+i-m-j]??0))));
 // The padded degree-two/degree-one resultant for F(T) and G_0(X)+G_1(X)T.
 const res21=(F,G0,G1)=>add(sc(mul(G1,G1),F[0]),sc(mul(G0,G1),-F[1]),sc(mul(G0,G0),F[2]));
 let bad=[],counts=[0,0],tests=[1,1],guards=1;
 for(const pp of Xi)for(const q of Xi)if(q!==pp)for(const e of Xi)if(e!==q&&e!==pp){
    const u=md(1-pp),v=md(1-q),w=md(1-e);
    // on the reflected grid, b, T' correspond directly to the reflected labels
    const rv=wr(q,e,pp);
    if(!rv||!rv[0]||!rv[1]||!b[u]||!b[v]||!b[w]){bad.push([pp,q,e,"raw guard",rv]);continue;}
    const C={[u]:inv(md(Wp*b[u]*dT[u])),[v]:inv(md(rv[0]*b[v]*dT[v])),[w]:inv(md(rv[1]*b[w]*dT[w]))};
    const unknown=Xi.filter(y=>C[y]===undefined);
    guards=md(guards*prod(rv));
    for(const x of Xi){
      const Z=Xi.filter(y=>x!==y),zV=Object.create(null);
      for(const y of Z){
        const f=mul([0,1],T(Z.filter(z=>z!==y))),g=sc(J(f),inv(at(f,y)));
        zV[y]=Object.fromEntries(Xi.map(z=>[z,at(g,z)]));
      }
      // coefficients of each elementary bivariate Laurent monomial X^a Z^b.
      function moment(i,k){
        const P=Object.create(null);
        for(const y of Z)for(const z of Xi){
          let a=+(unknown[0]===y)-+(unknown[0]===z),b=+(unknown[1]===y)-+(unknown[1]===z);
          const key=a+","+b;
          const c=div(i(y)*k(z)*zV[y][z],dT[z]);
          P[key]=md((P[key]??0)+div(c*(C[y]??1),(C[z]??1)));
        }
        return P;
      }
      const RU=y=>md(y-unknown[0]),RV=y=>md(y-unknown[1]);
      if(C[x]===undefined){
        // k(Y)=Y-x ignores the unknown V_x, restrict i=1,Y-minus-the-other-variable.
        const k=y=>md(y-x),j=+(unknown[0]===x),tag=j===0?"%d,0":"0,%d",
              a1=moment(y=>md(y-unknown[j]),k),a2=moment(y=>1,k);
        const get=(R,i)=>R[tag.replace("%d",String(i))]??0;
        const constant=get(a1,0),negative=get(a1,-1);
        if(get(a1,1))throw Error("unexpected positive coefficient");
        const out=md(get(a2,1)*negative*negative-get(a2,0)*negative*constant+get(a2,-1)*constant*constant);
        counts[0]++;
        if(out)tests[0]=md(tests[0]*out);else bad.push([pp,q,e,x,"unknown",a1,a2,constant,negative]);
      }else{
        const fx=moment(RV,RV),fz=moment(RU,RU),g=moment(RV,RU),h=moment(RU,RV);
        const F=[fx["-1,0"]??0,fx["0,0"]??0,fx["1,0"]??0],
              H=[fz["0,-1"]??0,fz["0,0"]??0,fz["0,1"]??0];
        const G0=[g["0,-1"]??0,g["1,-1"]??0],G1=[g["0,0"]??0,g["1,0"]??0];
        const H0=[h["-1,0"]??0,h["0,0"]??0],H1=[h["-1,1"]??0,h["0,1"]??0];
        const det1=syl(F,res21(H,G0,G1),2,2),det2=syl(F,res21(H,H0,H1),2,2);
        counts[1]++;
        if(det1||det2)tests[1]=md(tests[1]*(det1||det2));
        else bad.push([pp,q,e,x,"known",F,H,G0,G1,H0,H1]);
      }
    }
 }
 return {p,Xi,counts,tests,guards,Nbad:bad.length,bad:bad.slice(0,5)};
}
const expected=[[1373,[743,736],1074],[2029,[791,1766],518]];
for(const [p,t,g] of expected){const o=run(p);if(!o||o.Nbad||o.counts.join()!=="120,180"||o.tests.join()!==t.join()||o.guards!==g)throw Error(JSON.stringify(o));console.log(JSON.stringify(o));}
