function treesThrough(maxOrder){
 const all=[{children:[],height:0,size:1,density:1,automorphisms:1}];
 for(let size=2;size<=maxOrder;size++){
   const stop=all.length;
   function gather(remaining,start,children,density){
      if(!remaining){
         let aut=1;
         for(let i=0;i<children.length;i++){
            aut*=all[children[i]].automorphisms;
            let multiplicity=1;
            for(let j=i-1;j>=0&&children[j]===children[i];j--)multiplicity++;
            aut*=multiplicity;
         }
         all.push({children,size,density:size*density,height:1+Math.max(...children.map(i=>all[i].height)),automorphisms:aut});
         return;
      }
      for(let i=start;i<stop && all[i].size<=remaining;i++)gather(remaining-all[i].size,i,[...children,i],density*all[i].density);
   }
   gather(size-1,0,[],1);
 }
 return all;
}
function check(order,modulus,diagonal,depth,extraBush=false){
 const reduce=a=>((a%modulus)+modulus)%modulus;
 const inverse=a=>{
   let [r,s,u,v]=[modulus,reduce(a),0,1];
   while(s){const q=Math.floor(r/s);[r,s,u,v]=[s,r-q*s,v,u-q*v];}
   return r===1?reduce(u):null;
 };
 const all=treesThrough(order+1);
 const paid=all.filter(t=>t.size<=order);
 const chosen=all.flatMap((t,i)=>t.height<=depth&&(t.size<=order||(extraBush&&t.size===order+1&&t.height===1))?[i]:[]);
 const at=new Map(chosen.map((id,i)=>[id,i]));
 const n=chosen.length, one=chosen.map(()=>1);
 const apply=(v,gamma)=>chosen.map((id,i)=>reduce(gamma*v[i]+all[id].children.reduce((s,k)=>s+v[at.get(k)],0)));
 function profiles(gamma){
    const result=[];
    for(const t of all){
      result.push(t.children.reduce((v,k)=>{
          const u=apply(result[k],gamma);
          return v.map((a,i)=>reduce(a*u[i]));
      },one));
    }
    return result;
 }
 const shifted=profiles(diagonal), M=chosen.map(id=>[...shifted[id],all[id].size<=order?inverse(all[id].density):0]);
 const known=chosen.map(id=>all[id].automorphisms).reduce((v,a)=>reduce(v*a),1);
 let det=1;
 for(let j=0;j<n;j++){
    const k=M.findIndex((row,i)=>i>=j&&inverse(row[j])!==null);
    if(k<0)throw Error("No unit pivot on sample");
    if(k!==j){det=reduce(-det);[M[j],M[k]]=[M[k],M[j]];}
    det=reduce(det*M[j][j]);
    const inv=inverse(M[j][j]);
    for(let i=j;i<=n;i++)M[j][i]=reduce(M[j][i]*inv);
    for(let r=0;r<n;r++)if(r!==j&&M[r][j]){
      const g=M[r][j];
      for(let i=j;i<=n;i++)M[r][i]=reduce(M[r][i]-g*M[j][i]);
    }
 }
 if(det!==known)throw Error("determinant mismatch");
 const weights=M.map(row=>row[n]), residual=t=>{const i=all.indexOf(t);return reduce(t.density*shifted[i].reduce((z,x,j)=>z+x*weights[j],0)-1);};
 const failures=paid.filter(t=>residual(t)).map(t=>[t.size,t.height,residual(t)]);
 const nextFailures=all.filter(t=>t.size===order+1&&residual(t)).length;
 return {order,modulus,diagonal,depth,stages:n,paid:paid.length,det,failures,nextFailures};
}
function D(n,g,modulus){
 const mod=x=>((x%modulus)+modulus)%modulus;
 let previous=0,current=1;
 for(let k=1;k<=n;k++)[previous,current]=[current,mod((1-2*k*g)*current-k*(k-1)*g*g*previous)];
 return current;
}

const examples = [
 [2,11,6,0], [3,11,5,1], [4,17,5,2], [5,11,7,3],
 [6,11,3,4], [7,11,5,5], [5,121,11,4,true], [5,121,40,3]
];
for(const example of examples) {
 const answer=check(...example);
 if(answer.failures.length||!answer.nextFailures)throw Error("order verification failed");
 if(answer.depth===answer.order-2&&D(answer.order-1,answer.diagonal,answer.modulus))throw Error("Laguerre identity failed");
 console.log(JSON.stringify(answer));
}
const negative=check(5,11,1,3);
if(JSON.stringify(negative.failures)!==JSON.stringify([[5,4,8]]))throw Error("unexpected negative check");
console.log(JSON.stringify(negative));
