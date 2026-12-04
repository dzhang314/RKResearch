"use strict";
function replay(p){
 const mod=x=>(x%p+p)%p;
 const pow=(x,n)=>{let w=1;for(let i=0;i<n;i++)w=mod(w*x);return w;};
 const inverse=x=>{const y=pow(mod(x),p-2);if(mod(x*y)!==1)throw Error("nonunit");return y;};
 const frac=(x,y)=>mod(x*inverse(y));
 const big=x=>Number(BigInt(x)%BigInt(p));
 const factorial=n=>{let q=1;for(let j=2;j<=n;j++)q*=j;return q;};
 const choose=(n,k)=>factorial(n)/factorial(k)/factorial(n-k);
 const dot=(x,y)=>mod(x.reduce((u,v,i)=>u+v*y[i],0));
 const gamma=frac(10,83),r=inverse(gamma);
 const poly=[-1,30,-210,560,-630,252];
 const nodes=Array.from({length:p},(_,i)=>i).filter(x=>poly.reduceRight((acc,c)=>mod(acc*x+c),0)===0);
 if(nodes.length!==5)return;
 const cards=nodes.map((x,i)=>{
   let coefficients=[1],unit=1;
   nodes.forEach((y,j)=>{
     if(i===j)return;
     const next=Array(coefficients.length+1).fill(0);
     coefficients.forEach((v,k)=>{next[k]=mod(next[k]-v*y);next[k+1]=mod(next[k+1]+v);});
     coefficients=next;unit=mod(unit*(x-y));
   });
   return coefficients.map(v=>frac(v,unit));
 });
 const integral=(f,x)=>mod(f.reduce((sum,c,k)=>sum+frac(c*pow(x,k+1),k+1),0));
 const g=nodes.map(x=>cards.map(f=>integral(f,x)));
 const w=cards.map(f=>integral(f,1));
 const bmat=g.map((row,i)=>row.map((x,j)=>mod(x-(i===j?gamma:0))));

 const widths=[1,2,3,4,5,5,5,5,5];
 const starts=widths.map((_,k)=>widths.slice(0,k).reduce((sum,x)=>sum+x,0));
 const n=37, firstNew=n-2, secondNew=n-1;
 const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?gamma:0));
 function interpolation(width,x,j){
   let value=1;
   for(let i=0;i<width;i++)if(i!==j)value=mod(value*frac(x-nodes[i],nodes[j]-nodes[i]));
   return value;
 }
 for(let k=1;k<=8;k++){
   const oldWidth=widths[k-1];
   const transport=nodes.map(x=>Array.from({length:oldWidth},(_,j)=>interpolation(oldWidth,x,j)));
   for(let i=0;i<widths[k];i++){
     const row=A[starts[k]+i];
     for(let j=0;j<oldWidth;j++)row[starts[k-1]+j]=dot(bmat[i],transport.map(x=>x[j]));
   }
 }
 const anchor=starts[8];
 for(const j of [firstNew,secondNew])for(let k=0;k<anchor;k++)A[j][k]=A[anchor][k];
 for(let i=0;i<5;i++){
   A[firstNew][starts[8]+i]=w[i];
   A[firstNew][starts[7]+i]=mod(A[firstNew][starts[7]+i]-w[i]);
 }
 A[secondNew][firstNew]=1;A[secondNew][anchor]=mod(-1);
 const b=Array(n).fill(0);w.forEach((x,j)=>{b[anchor+j]=x;});
 const alpha=frac(big("-93856580962030960"),big("47594230181819111"));
 const beta=frac(big("-554804182763150300"),big("3950321105090986213"));
 b[anchor]=mod(b[anchor]-alpha-beta);b[firstNew]=alpha;b[secondNew]=beta;
 const saved=[],advance=[];
 for(let k=1;k<=9;k++){
   const end=saved.length;
   function visit(remaining,start,children){
     if(remaining===0){
       const density=children.reduce((v,t)=>mod(v*saved[t].density),k);
       const phi=A.map((_,i)=>children.reduce((v,t)=>mod(v*advance[t][i]),1));
       if(mod(dot(phi,b)*density)!==1)throw Error("rooted order condition");
       saved.push({size:k,density});advance.push(A.map(row=>dot(row,phi)));return;
     }
     for(let j=start;j<end&&saved[j].size<=remaining;j++)visit(remaining-saved[j].size,j,[...children,j]);
   }
   visit(k-1,0,[]);
 }
 if(saved.length!==486)throw Error("rooted tree count");
 let chain=Array(n).fill(1);
 for(let k=1;k<10;k++)chain=A.map(row=>dot(row,chain));
 const defect=mod(dot(chain,b)*mod(factorial(10))-1);
 if(!defect)throw Error("order-ten chain");
 const denominator=Array.from({length:12},(_,s)=>mod((-1)**s*choose(11,s)));
 const expected=denominator.map((_,k)=>k===11?0:k===10?3:
   mod(Array.from({length:k+1},(_,j)=>frac(denominator[k-j]*pow(r,j),mod(factorial(j)))).reduce((x,y)=>x+y,0)));
 const observed=[...denominator];
 let v=Array(n).fill(1);
 for(let k=1;k<=11;k++){
   const mu=mod(dot(v,b)*pow(r,k));
   for(let j=0;j<=11-k;j++)observed[k+j]=mod(observed[k+j]+mu*(-1)**j*choose(11-k,j));
   v=A.map((row,i)=>dot(row.slice(0,i),v.slice(0,i)));
 }
 if(v.some(Boolean)||String(expected)!==String(observed))throw Error("stability function");
 return {p,nodes,stages:n,count:saved.length,orderTenChainDefect: defect,numerator:observed};
}
function isPrime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;}
let count=0;
for(let p=101;p<3000&&count<2;p++)if(isPrime(p)){
 const result=replay(p);
 if(result){console.log(JSON.stringify(result));count++;}
}
if(count!==2)throw Error("missing split primes");
