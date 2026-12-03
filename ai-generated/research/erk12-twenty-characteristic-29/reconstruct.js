
function arithmetic(p){
 const mod=x=>((x%p)+p)%p;
 const inverse=Array(p).fill(0);
 for(let i=1;i<p;i++){let a=p,b=i,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b,u,v]=[b,a-q*b,v,u-q*v];}if(a===1)inverse[i]=mod(u);}
 const div=(a,b)=>{const z=inverse[mod(b)];if(!z)throw Error("zero denominator");return mod(mod(a)*z);};
 const sum=a=>mod(a.reduce((x,y)=>x+y,0)),prod=a=>a.reduce((x,y)=>mod(x*y),1);
 const power=(x,n)=>{let r=1;for(;n>0;n>>=1,x=mod(x*x))if(n&1)r=mod(r*x);return r;};
 const ev=(a,x)=>a.reduceRight((r,y)=>mod(r*x+y),0);
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return c;};
 const nd=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const J=a=>[0,...a.map((x,j)=>div(x,j+1))];
 const integ=(a,j=0)=>sum(a.map((x,k)=>div(x,j+k+1)));
 const fit=(x,y)=>x.reduce((f,t,i)=>{
  const e=nd(x.filter((_,j)=>j!==i)), w=div(y[i],ev(e,t));
  return e.map((z,j)=>mod(z*w+f[j]));
 },x.map(()=>0));
 const solve=(a,b)=>{
  const n=a[0].length;
  const E=a.map((r,i)=>[...r,...(Array.isArray(b[i])?b[i]:[b[i]])].map(mod));let pos=0;
  for(let j=0;j<n;j++){
   const k=E.findIndex((r,i)=>i>=pos&&inverse[r[j]]);if(k<0)throw Error("singular");
   [E[pos],E[k]]=[E[k],E[pos]];
   const v=inverse[E[pos][j]];
   E[pos]=E[pos].map(x=>mod(v*x));
   for(let i=0;i<E.length;i++)if(i!==pos&&E[i][j]){const w=E[i][j];E[i]=E[i].map((x,k)=>mod(x-w*E[pos][k]));}
   pos++;
  }
  if(E.slice(n).some(x=>x.slice(n).some(Boolean)))throw Error("inconsistent");
  return E.slice(0,n).map(r=>Array.isArray(b[0])?r.slice(n):r[n]);
 };
 const dd=(c,a,b)=>{
  let u=0,v=0;
  for(let i=c.length-1;i>=0;i--){u=mod(u*a+v);v=mod(v*b+c[i]);}
  return u;
 };
 const half=div(1,2),k=div(3,4),a=half;
 const jac=[[1],[-2,4],[3,-15,15],[-4,36,-84,56],[5,-70,280,-420,210],[-6,120,-720,1800,-1980,792]];
 const jf=ev(jac[5],k);
 const dstar=(s,t,y)=>div((2*s-t)*y*y*(y-t),2*mod(s*t+(s*t-2*s-t*t+t)*y));
 const fixed=(tau,s,t,r,x)=>[tau,mod(s*tau),mod(t*tau),mod(r*tau),mod(x*tau),0,k,1];
 function cubic(tau,s,t,r,x){
   const F=fixed(tau,s,t,r,x);
   if(new Set(F).size<8||F.includes(a))return null;
   const ds=div(s*(2*s-t),2*(t-2)),dr=dstar(s,t,r),dx=dstar(s,t,x);
   const Q=nd(F);
   const M=[0,1,2,3,4].map(i=>{
      const del=nd(F.filter((_,j)=>j!==i));
      return [0,1,2,3].map(j=>mod((F[i]-a)*integ(del,j)));
   });
   const C=M[0].map((u,j)=>div(M[1][j]*ds+u*half,s-1));
   const row=(u,i,d)=>M[0].map((v,j)=>mod(-v*half+(u-1)*C[j]-M[i][j]*d));
   const H=[[0,1,2,3].map(j=>integ(Q,j)),row(r,3,dr),row(x,4,dx)];
   const coef=[...solve(H.map(x=>x.slice(0,3)),H.map(x=>-x[3])),1];
   const roots=[];
   for(let z=1;z<p;z++)if(z!==a&&!F.includes(z)&&ev(coef,z)===0)roots.push(z);
   return roots.length===3?roots:null;
 }
 function core(tau,s,t,r,x,z1,v,w,early=false){
   const T=[...fixed(tau,s,t,r,x).slice(0,6),z1,v,w,k,1];
   const indices=[...Array(11).keys()];
   const weighted=indices.map(i=>{const P=nd(T.filter((_,j)=>i!==j));const g=integ(P);return [mod(g*(T[i]-a)),div(g,ev(P,T[i]))];});
   const G0=weighted[0][0];if(weighted.some(x=>!x[0]))return null;
   const mass=weighted.map(x=>x[1]),G=weighted.map(x=>div(x[0],G0));
   const Y=T.map(u=>div(u,tau)),ds=div(s*(2*s-t),2*(t-2)),dr=dstar(s,t,r),dx=dstar(s,t,x);
   const slope=div(G[1]*ds+half,s-1),muY=mod(1+div(1,2*slope)),mu=mod(tau*muY);
   const D=y=>mod(-half+(y-1)*slope),d=G.slice(0,9).map((u,i)=>div(D(Y[i]),u));
   const doOld=div(t*t*(2*s-t),2*mod(4*s*t-6*s-3*t*t+4*t));
   if(!d[2]||!D(r)||!D(x)||mod(d[2]-doOld)===0)return null;
   const N=(y,h)=>mod((y-t)*h-div(y*(y-t)*(2*y-t),2*(t-2)));
   const F4=y=>prod([y,y-1,y-s,y-t]),g=z=>div(2*(t-2)*mod(s*t+(s*t-2*s-t*t+t)*z),t*t);
   const im=(y,h)=>[mod(F4(y)-g(r)*N(y,h)),mod((y-r)*N(y,h))],a1=im(x,d[4]),a2=im(0,d[5]);
   if(!mod(a1[0]*a2[1]-a1[1]*a2[0]))return null;
   const b=T[2],co=[0,0,0,div(t*t,3*power(tau,3)),div(-t,2*power(tau,4)),div(1,5*power(tau,5))];
   if(integ(mul(mul(nd(T.slice(6)),[-a,1]),co)))return null;
   const Ct=ev(co,b),C5=fit(T.slice(0,5),T.slice(0,5).map((u,i)=>mod(G[i]*ev(co,u))));
   const Pmu=ev(C5,mu),dk=mod(dd(C5,mu,b)*tau);
   if(!Ct||!Pmu)return null;
   const jacVal=(j,x)=>ev(jac[j],x);
   const Rsrc=[0,1,2,3,4].map(j=>{
     const y=fit(T.slice(0,9),T.slice(0,9).map((u,i)=>prod([G[i],u,jacVal(j,u)])));
     const dq=mod(dd(y,mu,b)*tau);
     return mod(-(Ct*dq-b*jacVal(j,b)*dk)*div((2*j+3)*(j+2),j+1));
   });
   const S0=x=>dot(Rsrc,Rsrc.map((_,i)=>jacVal(i,x)));
   if(S0(a))return null;
   const sig=div(muY-t+div(doOld*G[2],slope),Pmu);
   if(!sig||!jf)return null;
   const S=u=>mod(sig*S0(u));
   const rr=(u,i)=>mod((u-1)*(S(u)-div(S(k)*jacVal(5,u),jf))-div(prod([Ct,sig,tau,u-a,u-k,u-1,...T.slice(0,9).filter((_,j)=>i!==j&&j!==2).map(t=>mu-t)]),G0));
   const rv=rr(v,7),rw=rr(w,8);
   const ratio=u=>power(mod(4*(1-u)-1),2);
   if(!rw||ratio(v)===ratio(w))return null;
   const J0=u=>prod([half,power(1-u,2),power(u-a,2)]);
   const U0=u=>mod(J0(u)-div(prod([J0(k),u-1,jacVal(5,u)]),(k-1)*jf));
   const ar=u=>mod(div(power(prod([2,1-u,a-u,k-u]),2),3*half*half)-(ratio(w)-div(1,3))*U0(u));
   if(mod(ar(v)*rw-ar(w)*rv))return null;
   return {T,Y,d,mass,G,doOld,tau,r,s,t,x,a,k,half};
 }
 return {mod,div,sum,prod,power,ev,dot,mul,nd,J,integ,fit,solve,dd,dstar,cubic,core,a,half,k,jf};
}
function modDecimals(p){
 const mod=d=>Number(BigInt(d)%BigInt(p));const {div}=arithmetic(p);
 return [div(mod("29894533200634665"),mod("100000000000000000")),div(mod("12835015820054212"),mod("10000000000000000"))];
}

function literal(p,c){
 const {mod,div,sum,prod,power,ev,dot,J,fit,solve}=arithmetic(p);
 const {T,Y,d,mass,G,doOld,tau,r,s,t,x,a,k,half}=c;
 const IR=[2,3,6,7,8,9,10,11,12,13,14],RA=[2,3,4,6,7,8,9,10,11,12],RD=RA.slice(0,7);
 const ry=Array(15).fill(0),dz=ry.slice();
 IR.forEach((u,j)=>{ry[u]=Y[j];if(j<9)dz[u]=d[j];});
 for(const i of [4,5]){ry[i]=t;dz[i]=doOld;}
 const ds=dz[3],alpha=div(t,2*(t-2*s)),beta=mod(div(2,3)+alpha*(div(4*s,3)-2));
 const ee=y=>mod(div(2,3)+beta*(y-1)),Ls=mod(div(s*s,2)+ds);
 const p1=div(div(power(t,3),3)+ee(t)*doOld-div(t*t,2)-doOld,s*(s-1)),p0=mod(div(t*t,2)+doOld-s*p1);
 const Gs=fit([1,s,t],[half,div(Ls-div(power(s,4),4),ds),div(p0+p1*power(s,3)-div(power(t,4),4),doOld)]);
 const Hs=fit([1,s,t],[0,div(-Ls,2*ds),div(-div(p0,2)+s*ds*p1,doOld)]);
 const X=[ry,ry.map(y=>power(y,2)),dz,ry.map(y=>power(y,3)),ry.map((y,i)=>mod(y*dz[i])),ry.map(y=>power(y,4)),ry.map((y,i)=>mod(y*y*dz[i]))];
 const R=[[],[0]];
 const row=(i,ids,vs)=>{
    if(R.length!==i)throw Error("bad chronology");
    const w=Array(i).fill(0);
    ids.forEach((j,k)=>{if(j<=0||j>=i)throw Error("bad strict tap");w[j]=mod(w[j]+vs[k]);});
    w[0]=mod(ry[i]-sum(vs));R.push(w);
 };
 const read=(i,n,target)=>row(i,RA.slice(0,n),solve(X.slice(0,n).map(v=>RA.slice(0,n).map(j=>v[j])),target.slice(0,n)));
 row(2,[],[]);row(3,[2],[Ls]);row(4,[2,3],[p0,p1]);row(5,[2,3],[p0,p1]);
 const xt=i=>{const y=ry[i],z=dz[i];return [mod(div(y*y,2)+z),mod(div(power(y,3),3)+ee(y)*z),mod(alpha*(y-1)*z),mod(div(power(y,4),4)+ev(Gs,y)*z),mod(ev(Hs,y)*z)];};
 function checked(i,f){if(f.some((v,j)=>dot(R[i],X[j])!==v))throw Error("old input mismatch at row "+i);}
 for(const i of [6,7,8]){const f=xt(i);read(i,i-3,f);checked(i,f);}
 const trueRead=(i,j)=>mod(dot(R[i],X[5+j])-(j===0?div(power(ry[i],5),5):0));
 const PC=[0,1].map(h=>fit(Y.slice(0,5),IR.slice(0,5).map((i,j)=>mod(G[j]*trueRead(i,h)))));
 for(const i of [9,10,11,12]){
    const j=IR.indexOf(i);
    const f=[...xt(i),...PC.map((P,h)=>mod((h===0?div(power(ry[i],5),5):0)+div(ev(P,ry[i]),G[j])))];
    read(i,Math.min(i-3,7),f);checked(i,f);
 }
 row(13,[],[]);row(14,[],[]);
 const mp=div(2*(t-2)*mod(s*t-2*s-t*t+t),t*t),q=div(1,t-2);
 const top=ry.map((_,i)=>{const g=trueRead(i,0),h=trueRead(i,1);return mod(mp*(h-q*g)-g);});
 const VV=[ry.map(y=>power(y,5)),ry.map((y,i)=>mod(power(y,3)*dz[i])),top];
 const a0=T.map((z,j)=>prod([mass[j],1-z,a-z,2,k-z])),r0=T.map(z=>power(mod(4*(1-z)-1),2));
 const wb=[0,1].map(h=>VV.map((v,m)=>sum(IR.slice(0,9).map((i,j)=>prod([a0[j],power(r0[j],h),dot(R[i],v)-(m===0?div(power(ry[i],6),6):0)])))));
 const mods=[10,11].map(j=>[[j,1],...solve(X.map(v=>RD.map(k=>v[k])),X.map(v=>-v[j])).map((z,i)=>[RD[i],z])]);
 const [A,C]=mods.map(p=>VV.map(w=>sum(p.map(([i,z])=>z*w[i]))));
 const pivot=A.findIndex(Boolean);if(pivot<0)throw Error("zero top vector");
 const D=wb[1].map((x,i)=>mod(x-r0[8]*wb[0][i])),dc=div(D[pivot],A[pivot]);
 if(D.some((v,i)=>mod(v-dc*A[i])))throw Error("top vector mismatch");
 const W=wb[0].map((w,i)=>mod(w-div(dc*A[i],r0[7]-r0[8])));
 const pair=[[0,1],[0,2],[1,2]].find(([i,j])=>mod(A[i]*C[j]-A[j]*C[i]));if(!pair)throw Error("no top minor");
 const H0=solve(pair.map(j=>[mod(a0[8]*A[j]),mod(a0[8]*C[j])]),pair.map(j=>-W[j]));
 const pay=[[div(-dc,a0[7]*(r0[7]-r0[8]))],H0];
 for(const i of [11,12])pay[i-11].forEach((z,j)=>mods[j].forEach(([l,v])=>{if(l>=i)throw Error("noncausal top correction");R[i][l]=mod(R[i][l]+z*v);R[i][0]=mod(R[i][0]-z*v);}));
 const front=buildFront(p);
 const Ap=front.A.map(row=>row.map(x=>mod(half*x)));
 const scores=front.D.map((row,j)=>row.map(x=>div(x,power(half,j))));
 const evalDec=(clock,integrate)=>Array.from({length:9},(_,i)=>{
    const P=scores.map(row=>row[i]);return ev(integrate?J(P):P,clock);
 });
 const V=R.map(r=>r.map(x=>mod(tau*x))),clock=ry.map(y=>mod(1-tau*y));
 const weights=[1,p-1,mass[0],mass[1],1,p-1,...mass.slice(2)];
 for(const [m,j,l] of [[1,9,0],[5,6,4]]){
    for(let i=j+1;i<15;i++){const z=div(V[i][j]*weights[m],weights[j]);V[i][m]=mod(V[i][m]+z);V[i][l]=mod(V[i][l]-z);}
    for(let i=0;i<15;i++)if(div(V[i][m]??0,weights[m])!==div(V[i][j]??0,weights[j]))throw Error("companion column mismatch");
 }
 const rev=i=>23-i;
 for(let i=14;i>=0;i--){
    const earlier=Array.from({length:14-i},(_,j)=>14-j);
    const v=earlier.map(j=>div(weights[j]*V[j][i],weights[i]));
    const rows=earlier.map(j=>evalDec(clock[j],false));
    const head=evalDec(clock[i],true).map((z,k)=>mod(z-sum(rows.map((x,j)=>x[k]*v[j]))));
    Ap.push([...head,...v]);
 }
 const output=[...Array(9).fill(0),...weights.slice().reverse()],fold=new Map([[rev(14),0],[rev(13),8],[rev(1),rev(9)],[rev(5),rev(6)]]);
 const out=[],b=[],idx=[];
 for(let i=0;i<24;i++){
    const row=Array(out.length).fill(0);Ap[i].forEach((x,j)=>row[idx[j]]=mod(row[idx[j]]+x));
    if(fold.has(i)){
       const target=idx[fold.get(i)];idx.push(target);
       if(row.some((x,j)=>x!==(out[target][j]??0)))throw Error("fold equality failed");
       b[target]=mod(b[target]+output[i]);
    }else{idx.push(out.length);out.push(row);b.push(output[i]);}
 }
 if(out.length!==20||out.some((r,i)=>r.length!==i))throw Error("wrong strict matrix");
 return {A:out,b};
}
function buildFront(p){
 const {mod,div,sum,power,ev,J,solve}=arithmetic(p);
 const Q=s=>{const [a,b]=s.split("/").map(Number);return div(a,b??1);};
 const v=s=>s?s.split(" ").map(Q):[];
 const A=["","1/3","0 2/3","1/12 1/3 -1/12","7/4 -9 9/4 6","-3/64 9/8 -9/64 -27/64 -1/64","-65/4 81 9/4 -33 -1 -32"].map(v);
 const b=v("11/120 0 27/40 27/40 1/12 -8/15 1/120"),c=A.map(sum);
 A.push(b);
 const eye=(i,n)=>Array.from({length:n},(_,j)=>+(i===j));
 const rhs=[eye(0,8),eye(7,8),[...b,0],[...b.map((x,i)=>mod(x*c[i])),0]];
 const M=n=>[eye(0,n),Array(n).fill(1),Array.from({length:n},(_,j)=>div(1,j+1)),Array.from({length:n},(_,j)=>div(1,j+2))];
 const D3=solve(M(4),rhs);
 A.push(Array.from({length:8},(_,i)=>ev(J(D3.map(v=>v[i])),div(1,2))));
 const D=solve([...M(5),Array.from({length:5},(_,j)=>power(div(1,2),j))],[...rhs.map(x=>[...x,0]),eye(8,9)]);
 return {A,D};
}
function verifyTrees(p,{A,b},order){
 const {mod,dot}=arithmetic(p),one=b.map(()=>1);
 const apply=v=>A.map(r=>dot(r,v));
 const all=[{size:1,density:1,extension:apply(one)}];
 if(dot(b,one)!==1)throw Error("consistency");
 for(let n=2;n<=order;n++){
    const stop=all.length;
    function enumerate(rem,start,value,d){
       if(!rem){
          const density=mod(n*d),r=mod(density*dot(b,value)-1);
          if(r)throw Error("tree failed at size "+n+": "+r);
          all.push({size:n,density,extension:apply(value)});return;
       }
       for(let i=start;i<stop&&all[i].size<=rem;i++){
          const t=all[i];
          enumerate(rem-t.size,i,value.map((x,j)=>mod(x*t.extension[j])),mod(d*t.density));
       }
    }
    enumerate(n-1,0,one,1);
 }
 let v=one,fac=1;
 for(let n=1;n<=order+1;n++){fac=mod(fac*n);if(n>1)v=apply(v);}
 return {trees:all.length,chainResidual:mod(fac*dot(b,v)-1)};
}

function scanTreatingParametersAsFree(p){
 const ar=arithmetic(p);
 const {mod,div,nd,mul,ev,integ,prod,power,core,dstar,half,k,a}=ar;
 const eligible=[...Array(p).keys()].filter(v=>v!==a&&v!==0&&v!==k&&v!==1);
 const stats={p,total:0,quadratures:0,allMasses:0,paidTwo:0,paidThree:0,paidFour:0,gateRoots:0,success:0}, hits=[];
 const Q=[];
 function examine(S){
   stats.total++;
   const nodes=[...S,0,k,1];
   if(integ(nd(nodes)))return;
   stats.quadratures++;
   const G=Array(p).fill(0);
   for(const j of nodes)G[j]=mod((j-a)*integ(nd(nodes.filter(x=>x!==j))));
   if(nodes.some(j=>!G[j]))return;
   stats.allMasses++;
   for(const tau of S)for(const ss of S)if(ss!==tau)for(const tt of S)if(tt!==tau&&tt!==ss){
      const s=div(ss,tau),t=div(tt,tau);
      if(t===2||!mod(t-2*s)||!mod(4*s*t-6*s-3*t*t+4*t))continue;
      const ds=div(s*(2*s-t),2*(t-2));
      const slope=div(G[ss]*ds+G[tau]*half,s-1);
      if(!slope||!mod(-half*G[tau]+(t-1)*slope))continue;
      const candidates=[];
      for(const u of S)if(u!==tau&&u!==ss&&u!==tt){
        const y=div(u,tau);
        const M=mod(s*t+(s*t-2*s-t*t+t)*y);
        const D=mod(-half*G[tau]+(y-1)*slope);
        if(M&&D&&mod(D-G[u]*dstar(s,t,y))===0)candidates.push([u,y]);
      }
      if(candidates.length<1)continue;
      stats.paidTwo++;
      if(candidates.length<2)continue;
      stats.paidThree+=candidates.length*(candidates.length-1);
      const co=[0,0,0,div(t*t,3*power(tau,3)),div(-t,2*power(tau,4)),div(1,5*power(tau,5))];
      for(let ia=0;ia<candidates.length;ia++)for(let ib=ia+1;ib<candidates.length;ib++){
         const [a0,aY]=candidates[ia],[b0,bY]=candidates[ib];
         const tail=S.filter(v=>v!==tau&&v!==ss&&v!==tt&&v!==a0&&v!==b0);
         if(integ(mul(mul(nd([...tail,k,1]),[-a,1]),co)))continue;
         stats.paidFour+=2;
         for(const [r,x] of [[aY,bY],[bY,aY]])for(const first of tail)for(const v of tail)if(first!==v){
           const w=tail.find(y=>y!==first&&y!==v);
           let c=null;
           try{c=core(tau,s,t,r,x,first,v,w);}catch{}
           if(!c)continue;
           stats.gateRoots++;
           let tableau,res;
           try{tableau=literal(p,c);res=verifyTrees(p,tableau,12);}catch(e){hits.push({p,tau,s,t,r,x,first,v,w,failed:String(e)});continue;}
           if(!res.chainResidual){hits.push({p,tau,s,t,r,x,first,v,w,failed:"chain residual zero"});continue;}
           stats.success++;
           hits.push({p,tau,s,t,r,x,first,v,w,sites:c.T,...res,tableau});
         }
      }
   }
 }
 function selectors(start){
   if(Q.length===8){examine(Q);return;}
   for(let i=start;i<=eligible.length-(8-Q.length);i++){Q.push(eligible[i]);selectors(i+1);Q.pop();}
 }
 selectors(0);
 return {stats,hits};
}

if(process.argv.includes("--scan")){
 const primes=process.argv.slice(2).filter(x=>x!=="--scan").map(Number);
 for(const p of primes.length?primes:[13,17,19,23,29]){
    const r=scanTreatingParametersAsFree(p);
    console.log(JSON.stringify({stats:r.stats,hits:r.hits.map(({tableau,...x})=>x)}));
 }
}else{
 for(const [p,coords,expected] of [[29,[3,21,14,28,17,12],15],[841,[670,340,130,405,510,737],421]]){
    const [tau,s,x,z1,v,w]=coords;
    const cq=arithmetic(p).core(tau,s,20,12,x,z1,v,w);
    if(!cq)throw Error("Chart check failed");
    const tableau=literal(p,cq),res=verifyTrees(p,tableau,12);
    if(res.trees!==7813||res.chainResidual!==expected)throw Error("Unexpected tableau verification");
    console.log(JSON.stringify({modulus:p,coords,...res,tableau}));
 }
}
