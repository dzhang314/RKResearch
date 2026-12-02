function check(order,modulus) {
 const mod=x=>((x%modulus)+modulus)%modulus;
 const inverse=a=>{
   let r=modulus,s=mod(a),u=0,v=1;
   while(s){const q=Math.floor(r/s);[r,s,u,v]=[s,r-q*s,v,u-q*v];}
   if(r!==1)throw Error("Required denominator is not a unit");
   return mod(u);
 };
 const prod=xs=>xs.reduce((a,b)=>mod(a*b),1);
 const m=Math.ceil(order/2);
 const nodes=Array.from({length:m},(_,i)=>inverse((i+1)**2));
 const coeff=nodes.map((a,i)=>prod(nodes.filter((_,j)=>i!==j).map(x=>mod(-x*inverse(a-x)))));
 const scales= order%2 ? Array.from({length:order},(_,i)=>i+2):[1];
 const scaleWeights=order%2
  ? scales.map((a,i)=>mod(inverse(a)*prod(scales.filter((_,j)=>i!==j).map(x=>mod((1-x)*inverse(a-x))))))
  : [1];
 const blocks=[];
 for(let j=0;j<scales.length;j++)for(let n=1;n<=m;n++){
    const step=mod(scales[j]*inverse(n));
    blocks.push({size:n,step,diagonal:mod(step*inverse(2)),weight:mod(scaleWeights[j]*coeff[n-1]*step)});
 }
 const b=blocks.flatMap(x=>Array(x.size).fill(x.weight));
 const unit=b.map(()=>1);
 function apply(v){
   const out=[];
   for(const {size,step,diagonal} of blocks){
     let prefix=0;
     for(let i=0;i<size;i++){
       const x=v[out.length];
       out.push(mod(prefix*step+diagonal*x));
       prefix=mod(prefix+x);
     }
   }
   return out;
 }
 const c=apply(unit);
 const dot=v=>mod(v.reduce((z,x,i)=>z+x*b[i],0));
 const trees=[{size:1,density:1,iter:c}];
 let paid=1;
 if(dot(unit)!==1)throw Error("Consistency failed");
 for(let size=2;size<=order;size++){
   const stop=trees.length;
   function visit(remaining,start,v,density){
      if(!remaining){
         density=mod(size*density);
         if(mod(density*dot(v))!==1)throw Error("Tree equation failed");
         trees.push({size,density,iter:apply(v)});
         paid++;
         return;
      }
      for(let i=start;i<stop&&trees[i].size<=remaining;i++){
         const child=trees[i];
         visit(remaining-child.size,i,v.map((x,j)=>mod(x*child.iter[j])),mod(density*child.density));
      }
   }
   visit(size-1,0,unit,1);
 }
 let chain=unit,factorial=1;
 for(let j=1;j<=order+1;j++){
   factorial=mod(factorial*j);
   if(j>1)chain=apply(chain);
 }
 const nextChain=mod(factorial*dot(chain)-1);
 let v=unit;
 for(let j=0;j<m;j++){
    const left=apply(v.map((x,k)=>mod(x*c[k]))),right=apply(v);
    v=left.map((x,k)=>mod(x-c[k]*right[k]));
 }
 if(v.some(Boolean))throw Error("Commutator depth did not vanish");
 if(order%2&&nextChain!==mod(Array.from({length:order},(_,i)=>i+1).reduce((x,y)=>mod(x*y),1)))throw Error("Odd exact-order chain failed");
 return {order,modulus,stages:b.length,depth:m-1,paid,nextChain};
}
for(const modulus of [193,121])for(let p=2;p<=9;p++)console.log(JSON.stringify(check(p,modulus)));
