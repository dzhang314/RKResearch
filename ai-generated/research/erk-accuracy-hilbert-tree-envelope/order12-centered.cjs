// Same three input files as order12-matched-work.cjs.
const {loadMethods,M,simulate,err,fromDouble,S,mul}=require("./order12-matched-work.cjs");
const D=loadMethods(process.argv.slice(2));
function neumaier(a){let s=0,e=0;for(let x of a){let t=s+x;e+=Math.abs(s)>=Math.abs(x)?(s-t)+x:(x-t)+s;s=t;}return s+e;}
function variant(d,m,work,mode){
 const s=d.b.length,N=work/s,h=m.T/N;
 const A=d.A.map(row=>row.map((v,j)=>[j,Number(v)]).filter(q=>q[1])),b=d.b.map(Number);
 const c=mode===0?A.map(r=>r.reduce((x,[j,v])=>x+v,0)):d.c.map(Number),center=mode>=2, dot=mode>=3?neumaier:x=>x.reduce((a,b)=>a+b,0);
 let y=m.init.slice(),cor=y.map(()=>0);
 for(let i=0;i<N;i++){
  let K=[];
  for(let j=0;j<s;j++){
   let z=y.map((v,k)=>{
    let w=dot(A[j].map(([l,a])=>a*(center?K[l][k]-K[0][k]:K[l][k])));
    return v+h*(center&&j>0?c[j]*K[0][k]+w:w);
   });
   K.push(m.rhs64((i+c[j])*h,z));
  }
  y=y.map((v,k)=>{
   let w=h*((center?K[0][k]:0)+dot(b.map((a,l)=>a*(center?K[l][k]-K[0][k]:K[l][k]))));
   if(mode<4)return v+w;let z=w-cor[k],t=v+z;cor[k]=(t-v)-z;return t;
  });
 }
 return y.map(fromDouble);
}
function storage(d,m,work,center){
 // Data below are the represented binary64 tableau.
 const ar=d.A.map(row=>row.map((x,j)=>[j,fromDouble(Number(x))]).filter(q=>q[1])),br=d.b.map(x=>fromDouble(Number(x)));
 const c=center?d.c.map(x=>fromDouble(Number(x))):ar.map(row=>row.reduce((p,[j,v])=>p+v,0n));
 const s=br.length,N=work/s,h=BigInt(m.T)*S/BigInt(N);
 let y=m.init.map(x=>BigInt(x)*S);
 for(let i=0;i<N;i++){let K=[];for(let j=0;j<s;j++){
  let z=y.map((v,k)=>v+mul(h,(center&&j>0?mul(c[j],K[0][k]):0n)+ar[j].reduce((p,[l,x])=>p+mul(x,K[l][k]-(center?K[0][k]:0n)),0n)));
  K.push(m.rhs(BigInt(i)*h+mul(c[j],h),z));
 }
 y=y.map((v,k)=>v+mul(h,(center?K[0][k]:0n)+br.reduce((p,x,j)=>p+mul(x,K[j][k]-(center?K[0][k]:0n)),0n)));
 }
 return y;
}

const results=M.map(m=>({key:m.key,rows:[1600,3200,6400].map(work=>{
 const exact=m.exact();
 return {work,methods:D.map(d=>{
  const high=simulate(d,m,work,false);
  return {high:err(high,exact),storage:[false,true].map(c=>err(storage(d,m,work,c),high)),
          variants:[0,1,2,3,4].map(v=>err(variant(d,m,work,v),exact))};
 })};
})}));
console.log(JSON.stringify(results,null,2));
