#!/usr/bin/env node
// Independently check the generated precursor and all first-stage-copy tableaux.
const lines=require("fs").readFileSync(process.argv[2]??0,"utf8").trim().split("\n");
const [seed]=JSON.parse(lines.at(-1));
if(seed.name!=="RKR7p6"||seed.cols.length!==17||seed.vs.length!==28||seed.cols.some(x=>x.length!==28)||seed.diag.join()!=="0,1,1,1,1,1,1")throw Error("bad seed");

function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function rat(s){let [a,b="1"]=String(s).split("/");return [BigInt(a),BigInt(b)]}
let T=[[],[[]]];for(let k=2;k<=7;k++){let P=[];for(let j=1;j<k;j++)for(let t of T[j])P.push([j,t]);let Q=[];
function go(l,a,cs){if(!l){Q.push(cs);return}for(let i=a;i<P.length&&P[i][0]<=l;i++)go(l-P[i][0],i,[...cs,P[i][1]]);}
go(k-1,0,[]);T.push(Q)}
if(T.map(x=>x.length).join()!=="0,1,1,2,4,9,20,48")throw Error("enumeration");
function check(r,expand){
 let s=expand?r+6:7,M=Array.from({length:r},()=>Array.from({length:s},()=>Array(s).fill("0"))), B=Array.from({length:r},()=>Array(s).fill("0"));
 const idx=i=>expand?i+r-1:i;
 for(let k=0;k<r;k++)seed.vs.forEach(([i,j],v)=>{if(i===7)B[k][idx(j)]=seed.cols[k][v];else M[k][idx(i)][idx(j)]=seed.cols[k][v];});
 for(let i=1;i<7;i++)M[1][idx(i)][idx(i)]="1";
 if(expand)for(let i=0;i<r;i++){M[1][i][i]="1";if(i)M[1][i][i-1]="-1"}
 let H=1n;for(let x of [...M.flat(2),...B.flat()]){let [,d]=rat(x);H=H*d/gcd(H,d);}
 let q=H;for(let p of [2n,3n,5n])while(q%p===0n)q/=p;if(q!==1n)throw Error("unpaid");
 const lift=x=>{let [a,b]=rat(x);return a*(H/b)};
 M=M.map(m=>m.map(a=>a.map(lift)));B=B.map(a=>a.map(lift));
 for(let i=0;i<s;i++)for(let j=i;j<s;j++)for(let k=0;k<r;k++)if(M[k][i][j]!==((i===j&&k===1&&(expand||i>0))?H:0n))throw Error("shape");
 const zero=()=>Array(r).fill(0n), one=()=>[1n,...zero().slice(1)];
 function product(a,b){let z=zero();for(let i=0;i<r;i++)for(let j=0;j+i<r;j++)z[i+j]+=a[i]*b[j];return z}
 function add(a,b){return a.map((x,i)=>x+b[i]);}
 const cache=new Map;
 function stage(t){if(cache.has(t))return cache.get(t);let v=Array.from({length:s},one),n=1,f=1n;for(let u of t){let [w,l,d]=stage(u);n+=l;f*=d;
 let a=Array.from({length:s},(_,i)=>w.reduce((z,wj,j)=>add(z,product(M.map(a=>a[i][j]),wj)),zero()));
 v=v.map((vi,i)=>product(vi,a[i]));}const ret=[v,n,BigInt(n)*f];cache.set(t,ret);return ret;}
 let verified=0;
 for(let k=1;k<=6;k++)for(let t of T[k]){
  let [v,n,f]=stage(t),ys=v.reduce((z,w,i)=>add(z,product(B.map(b=>b[i]),w)),zero());
  if(f*ys[0]!==H**BigInt(n)||ys.slice(1).some(x=>x))throw Error("tree defect");
  verified++;
 }
 let t=[];for(let k=1;k<7;k++)t=[t];
 let [v,n,f]=stage(t),w=v.reduce((z,a,i)=>z+a[0]*B[0][i],0n),h=H**BigInt(n);
 if(3n*(f*w-h)!==-10n*h)throw Error("next tall unit");
 console.log({r,expand,stages:s,verified,nextTall:"-10/3"});
}
check(17,false);for(let r=2;r<=17;r++)check(r,true);
