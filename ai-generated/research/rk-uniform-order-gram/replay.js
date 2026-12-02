"use strict";
const gcd=(a,b)=>{while(b){const z=a%b;a=b;b=z;}return a<0n?-a:a;};
const lcm=(a,b)=>a/gcd(a,b)*b;
function midpoint(m){
 const s=m*(m+1)/2;
 const denA=Array.from({length:m},(_,i)=>BigInt(2*(i+1))).reduce(lcm,1n);
 const A=[],weights=[];
 for(let n=1;n<=m;n++){
   const N=BigInt(n);
   let u=1n,v=N;
   for(let j=1;j<=m;j++)if(j!==n){u*=N*N;v*=N*N-BigInt(j*j);}
   const f=gcd(u,v)*(v<0n?-1n:1n);
   u/=f;v/=f;
   const offset=A.length;
   for(let i=0;i<n;i++){
     const row=Array(s).fill(0n);
     for(let j=0;j<i;j++)row[offset+j]=denA/N;
     row[offset+i]=denA/(2n*N);
     A.push(row);weights.push([u,v]);
   }
 }
 const denB=weights.map(a=>a[1]).reduce(lcm,1n);
 return {A,denA,B:weights.map(([u,v])=>u*(denB/v)),denB};
}
function gram({A,denA,B,denB},p,returnMatrices=false){
 const n=A.length+1;
 const zero=()=>Array.from({length:n},()=>Array(n).fill(0n));
 const initial=Array.from({length:n},()=>Array(n).fill(1n));
 const mats=[initial],extended=[];
 const proof=[0n];
 for(let g=0;g<p;g++){
   if(g){
     const L=A.map(row=>[...row.map(a=>a*BigInt(g)),0n]);
     L.push([...Array(n-1).fill(0n),denA]);
     const sparse=L.map(row=>row.map((v,j)=>[v,j]).filter(([v])=>v));
     const old=mats[g-1],left=zero(),both=zero();
     for(let i=0;i<n;i++)for(const [v,k] of sparse[i])for(let j=0;j<n;j++)left[i][j]+=v*old[k][j];
     for(let j=0;j<n;j++)for(const [v,k] of sparse[j])for(let i=0;i<n;i++)both[i][j]+=v*left[i][k];
     extended[g]=both;
     const next=zero();
     for(let k=1;k<=g;k++){
        for(let i=0;i<n;i++)for(let j=0;j<n;j++)next[i][j]+=extended[k][i][j]*mats[g-k][i][j];
     }
     mats.push(next);
   }
   const ell=[...B.map(b=>BigInt(g+1)*b),-denB],M=mats[g];
   proof[g]=ell.reduce((z,b,i)=>z+b*M[i].reduce((r,a,j)=>r+a*ell[j],0n),0n);
 }
 return returnMatrices ? {proof,mats} : proof;
}
function explicitPlane({A,denA,B,denB},p){
 const all=[[Array(A.length).fill(1n)]],sums=[];
 for(let g=0;g<p;g++){
   if(g){
     const list=[];
     for(let k=1;k<=g;k++){
       for(const child of all[k-1]){
          const ext=A.map(row=>BigInt(k)*row.reduce((r,a,i)=>r+a*child[i],0n));
          for(const other of all[g-k])list.push(ext.map((a,i)=>a*other[i]));
       }
     }
     all.push(list);
   }
   sums.push(all[g].reduce((r,v)=>{
      const d=BigInt(g+1)*v.reduce((a,x,i)=>a+x*B[i],0n)-denB*denA**BigInt(g);
      return r+d*d;
   },0n));
 }
 return sums;
}

const rk4={A:[[0n,0n,0n,0n],[1n,0n,0n,0n],[0n,1n,0n,0n],[0n,0n,2n,0n]],denA:2n,B:[1n,2n,2n,1n],denB:6n};
for (const [tableau,failure] of [[rk4,5],[midpoint(2),5],[midpoint(4),9],[{...rk4,B:[1n,2n,3n,0n]},2]]) {
 const compressed=gram(tableau,9),expanded=explicitPlane(tableau,9);
 if(compressed.some((x,i)=>x!==expanded[i])||compressed.findIndex(x=>x>0n)+1!==failure) {
   throw Error("Plane-tree comparison failed");
 }
 console.log(JSON.stringify({stages:tableau.A.length,firstFailure:failure,checkedThrough:9}));
}
const exact=gram(midpoint(10),21);
if(exact.slice(0,20).some(Boolean)||exact[20]<=0n)throw Error("Order-20 certificate failed");
console.log(JSON.stringify({stages:55,firstFailure:21,positiveIntegerNumerator:String(exact[20])}));

function floatingGram(tableau,p){
 const {A,denA,B,denB}=tableau;
 const n=A.length+1;
 const z=()=>Array.from({length:n},()=>Array(n).fill(0));
 const values=A.map(row=>row.map(a=>Number(a)/Number(denA)));
 const weights=B.map(b=>Number(b)/Number(denB));
 const mats=[Array.from({length:n},()=>Array(n).fill(1))], ext=[], loss=[];
 for(let g=0;g<p;g++){
   if(g){
     const L=values.map(row=>[...row.map(a=>a*g),0]);
     L.push([...Array(n-1).fill(0),1]);
     const prev=mats[g-1],left=z(),both=z(),next=z();
     for(let i=0;i<n;i++)for(let k=0;k<n;k++)for(let j=0;j<n;j++)
       left[i][j]+=L[i][k]*prev[k][j];
     for(let i=0;i<n;i++)for(let k=0;k<n;k++)for(let j=0;j<n;j++)
       both[i][j]+=left[i][k]*L[j][k];
     ext[g]=both;
     for(let k=1;k<=g;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)
       next[i][j]+=ext[k][i][j]*mats[g-k][i][j];
     mats.push(next);
   }
   const ell=[...weights.map(x=>(g+1)*x),-1];
   const G=mats[g];
   let total=0;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++)total+=ell[i]*G[i][j]*ell[j];
   loss.push(total);
 }
 return loss;
}
const mid=midpoint(5);
for(const k of [null,12,20,28,36,44]){
 const scale=k===null?1n:2n**BigInt(k), B=mid.B.map(x=>x*scale);
 if(k!==null){B[0]+=mid.denB;B[1]-=mid.denB;}
 const t={...mid,B,denB:mid.denB*scale};
 const exact=gram(t,10);
 const asFloat=exact.map((x,g)=>Number(x)/Number((t.denB*t.denA**BigInt(g))**2n));
 console.log(JSON.stringify({perturbation:k===null?"zero":"2^-"+k,exactLoss:asFloat.reduce((a,b)=>a+b,0),floatLoss:floatingGram(t,10).reduce((a,b)=>a+b,0)}));
}

function integerRank(input){
 const a=input.map(r=>r.slice());
 let row=0;
 for(let j=0;j<a[0].length && row<a.length;j++){
   const k=a.findIndex((r,i)=>i>=row && r[j]!==0n);
   if(k<0)continue;
   [a[k],a[row]]=[a[row],a[k]];
   for(let i=row+1;i<a.length;i++){
     if(a[i][j]===0n)continue;
     const P=a[row][j], Q=a[i][j];
     for(let c=j;c<a[i].length;c++) a[i][c]=P*a[i][c]-Q*a[row][c];
     const d=a[i].slice(j+1).reduce(gcd,0n);
     if(d)for(let c=j+1;c<a[i].length;c++)a[i][c]/=d;
   }
   row++;
 }
 return row;
}
for(const p of [4,5]){
 const t=midpoint(2),s=t.A.length,{mats}=gram(t,p,true);
 const H=Array.from({length:s+1},()=>Array(s+1).fill(0n));
 for(let g=0;g<p;g++){
   const d=t.denA**BigInt(2*(p-1-g));
   for(let i=0;i<=s;i++)for(let j=0;j<=s;j++){
     H[i][j]+=d*(i===s?1n:BigInt(g+1))*(j===s?1n:BigInt(g+1))*mats[g][i][j];
   }
 }
 const r=integerRank(H),r0=integerRank(H.slice(0,s).map(row=>row.slice(0,s)));
 if((r===r0)!==(p===4))throw Error("Fixed-A rank check failed");
 console.log(JSON.stringify({stages:s,order:p,gramRank:r0,augmentedRank:r}));
}
