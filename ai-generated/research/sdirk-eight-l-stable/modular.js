const fs = require("node:fs");
const vm = require("node:vm");
const base = fs.readFileSync(process.argv[2], "utf8");
function between(start, end) {
  const i = base.indexOf(start), j = base.indexOf(end, i);
  if (i < 0 || j < 0) throw Error("missing source marker " + start);
  return base.slice(i,j);
}
const end=base.indexOf("module.exports");
if(end<0)throw Error("missing modular reconstruction marker");
const wrapper=`function extension(p,rk){
 const {A,b,g}=rk,{mod,div,dot,apply,plus}=arithmetic(p),one=b.map(()=>1);
 const f=apply(A,apply(A,one).map(x=>mod(x*x*x*x)));
 const lambda=div(f[10]-f[6],f[2]-f[9]);
 const delta=[0,0,mod(-lambda),0,0,0,p-1,0,0,lambda,1];
 const v=[];
 A.forEach((row,i)=>v.push(div(1-dot(row.slice(0,i),v),row[i])));
 const rInf=mod(1-dot(b,v)),w=div(mod(rInf*g*g),dot(delta,v));
 const base=[...A[10].slice(0,10),0];
 const Anew=[...A.map(row=>[...row,0,0,0]),[...plus(base,delta),g,0,0],
   [...base.slice(0,10),p-1,1,g,0],[...base.slice(0,10),p-1,0,1,g]];
 const u=mod(div(2,5)*w),v3=mod(-g*div(3,5)*w);
 const bnew=[...b.slice(0,10),mod(b[10]-u-v3),0,u,v3];
 const T=[];Anew.forEach((row,i)=>T.push(div(1-dot(row.slice(0,i),T),row[i])));
 if(mod(1-dot(bnew,T)))throw Error("limiting response");
 const check=verify(p,{A:Anew,b:bnew});
 const c=apply(Anew,bnew.map(()=>1));
 const bush=mod(9*dot(bnew,c.map(x=>mod(mod(x*x)**4)))-1);
 if(!bush)throw Error("order-nine bush");
 return {p,lambda,u,v3,check,bush};
}\nfor (const [p,s,t,c] of [[43,26,11,31],[1849,1230,1172,1622]])console.log(JSON.stringify(extension(p,tableau(p,s,t,c))));`;
vm.runInNewContext(base.slice(0,end)+wrapper,{console});
