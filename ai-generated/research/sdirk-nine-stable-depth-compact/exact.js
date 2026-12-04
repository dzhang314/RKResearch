"use strict";
// Basis: 1, r, a, ra, b, rb, ab, rab.
// r^2=70, a^2=63(35+2r), b^2=63(35-2r).
const dimension=8;
const zeros=()=>Array(dimension).fill(0n);
const basis=(i,x=1n)=>{const v=zeros();v[i]=x;return v;};
const addV=(v,w)=>v.map((x,i)=>x+w[i]);
const scaleV=(v,c)=>v.map(x=>x*c);
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;}
function basisProduct(i,j){
 let terms=[[i^j,1n]];
 const both=i&j;
 for(const [bit,sign] of [[4,-1n],[2,1n]]){
   if(both&bit)terms=terms.flatMap(([mask,c])=>[
     [mask,2205n*c],[mask^1,126n*sign*c*(mask&1?70n:1n)]
   ]);
 }
 if(both&1)terms=terms.map(([mask,c])=>[mask,70n*c]);
 const v=zeros();for(const [i,x] of terms)v[i]+=x;
 return v.flatMap((x,i)=>x?[[i,x]]:[]);
}
const multiplication=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>basisProduct(i,j)));
function mulV(v,w){
 const out=zeros();
 for(let i=0;i<8;i++)if(v[i])for(let j=0;j<8;j++)if(w[j]){
   const p=v[i]*w[j];
   for(const [k,c] of multiplication[i][j])out[k]+=p*c;
 }
 return out;
}
function simplify(v,d){
 if(!d)throw Error("division by zero");
 let g=v.reduce((value,x)=>gcd(value,x),d);
 if(d<0n)g=-g;
 return [v.map(x=>x/g),d/g];
}
const rat=(n,d=1)=>simplify(basis(0,BigInt(n)),BigInt(d));
const zero=rat(0),one=rat(1);
const add=([v,d],[w,e])=>simplify(addV(scaleV(v,e),scaleV(w,d)),d*e);
const neg=([v,d])=>[scaleV(v,-1n),d];
const sub=(x,y)=>add(x,neg(y));
const mul=([v,d],[w,e])=>simplify(mulV(v,w),d*e);
function inv([v,d]){
 const i=v.findLastIndex(x=>x!==0n);
 if(i<0)throw Error("zero inverse");
 if(i===0)return simplify(basis(0,d),v[0]);
 const bit=i>=4?4:i>=2?2:1;
 const conj=v.map((x,i)=>i&bit?-x:x);
 const norm=mulV(v,conj);
 if(norm.slice(bit).some(Boolean))throw Error("norm did not descend");
 return mul(simplify(conj,d),inv(simplify(norm,d*d)));
}
const div=(x,y)=>mul(x,inv(y));
const sum=xs=>xs.reduce(add,zero);
const dot=(xs,ys)=>sum(xs.map((x,i)=>mul(x,ys[i])));
function evalPoly(f,x){return f.reduceRight((v,c)=>add(mul(v,x),c),zero);}
function integrate(f){return [zero,...f.map((x,i)=>div(x,rat(i+1)))];}
const node=(index,sign)=>add(rat(1,2),simplify(basis(index,BigInt(sign)),126n));
const nodes=[node(2,-1),node(4,-1),rat(1,2),node(4,1),node(2,1)];
function verify(useRationalNodes){
const sites=useRationalNodes?Array.from({length:9},(_,i)=>rat(i,8)):nodes;
const stageCount=sites.length;
function interpolation(width,x,j){
 let value=one;
 for(let i=0;i<width;i++)if(i!==j)value=mul(value,div(sub(x,sites[i]),sub(sites[j],sites[i])));
 return value;
}
const cards=sites.map((x,i)=>{
 let f=[one];
 for(let j=0;j<stageCount;j++)if(i!==j){
   const next=Array(f.length+1).fill(zero);
   f.forEach((v,k)=>{next[k]=sub(next[k],mul(v,sites[j]));next[k+1]=add(next[k+1],v);});
   f=next;
 }
 const scale=inv(evalPoly(f,x));
 return f.map(v=>mul(v,scale));
});
const integrals=cards.map(integrate);
const gamma=rat(10,83);
const w=integrals.map(f=>evalPoly(f,one));
const B=sites.map((x,i)=>integrals.map((f,j)=>sub(evalPoly(f,x),i===j?gamma:zero)));
const widths=Array.from({length:9},(_,k)=>Math.min(k+1,stageCount));
const starts=widths.map((_,k)=>widths.slice(0,k).reduce((sum,x)=>sum+x,0));
const n=starts[8]+widths[8]+2, xstage=n-2, ystage=n-1;
const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?gamma:zero));
for(let k=1;k<=8;k++){
 const oldWidth=widths[k-1];
 const transport=sites.map(x=>Array.from({length:oldWidth},(_,j)=>interpolation(oldWidth,x,j)));
 for(let i=0;i<widths[k];i++)for(let j=0;j<oldWidth;j++){
   A[starts[k]+i][starts[k-1]+j]=dot(B[i],transport.map(row=>row[j]));
 }
}
const anchor=starts[8];
for(const j of [xstage,ystage])for(let k=0;k<anchor;k++)A[j][k]=A[anchor][k];
for(let j=0;j<widths[8];j++)A[xstage][starts[8]+j]=w[j];
for(let j=0;j<widths[7];j++){
 const coefficient=dot(w,sites.map(site=>interpolation(widths[7],site,j)));
 A[xstage][starts[7]+j]=sub(A[xstage][starts[7]+j],coefficient);
}
A[ystage][xstage]=one;A[ystage][anchor]=rat(-1);
const weights=Array(n).fill(zero);
w.forEach((x,j)=>{weights[anchor+j]=x;});
const alpha=rat(-93856580962030960n,47594230181819111n);
const beta=rat(-554804182763150300n,3950321105090986213n);
weights[anchor]=sub(sub(weights[anchor],alpha),beta);
weights[xstage]=alpha;weights[ystage]=beta;
function commonDenominator(xs){return xs.reduce((lcm,[,d])=>lcm/gcd(lcm,d)*d,1n);}
const depths=[];
for(let i=0;i<n;i++){
  if(sub(A[i][i],gamma)[0].some(Boolean))throw Error("common diagonal");
  if(A[i].slice(i+1).some(([v])=>v.some(Boolean)))throw Error("upper-triangular entry");
  const parents=depths.filter((_,j)=>A[i][j][0].some(Boolean));
  depths.push(1+Math.max(0,...parents));
}
const layers=Math.max(...depths.filter((_,i)=>weights[i][0].some(Boolean)));
if(layers!==11)throw Error("active dependency depth "+layers);
const DA=commonDenominator(A.flat()),DW=commonDenominator(weights);
const intA=A.map(row=>row.flatMap(([v,d],j)=>v.some(Boolean)?[[j,scaleV(v,DA/d)]]:[]));
const intW=weights.map(([v,d])=>scaleV(v,DW/d));
function apply(matrix,v){
 return matrix.map(row=>row.reduce((sum,[j,x])=>addV(sum,mulV(x,v[j])),zeros()));
}
function intDot(x,y){return x.reduce((sum,v,i)=>addV(sum,mulV(v,y[i])),zeros());}
const seen=[],advanced=[];
for(let size=1;size<=9;size++){
 const end=seen.length;
 function visit(remaining,first,children){
   if(remaining===0){
     const density=children.reduce((product,t)=>product*seen[t].density,BigInt(size));
     const phi=A.map((_,i)=>children.reduce((v,t)=>mulV(v,advanced[t][i]),basis(0)));
     const actual=scaleV(intDot(intW,phi),density);
     const target=DW*DA**BigInt(size-1);
     if(actual[0]!==target||actual.slice(1).some(Boolean))throw Error("rooted order condition "+seen.length);
     seen.push({size,density});advanced.push(apply(intA,phi));return;
   }
   for(let j=first;j<end&&seen[j].size<=remaining;j++)visit(remaining-seen[j].size,j,[...children,j]);
 }
 visit(size-1,0,[]);
}
if(seen.length!==486)throw Error("rooted count");
const intN=intA.map((row,i)=>row.filter(([j])=>i!==j));
const numeratorScale=36288000000000000n;
const expected=["36288000000000000","-97977600000000000","-67314240000000000","286778016000000000","161185399200000000","-434143302768000000","-389394734954400000","331198112517840000","582016022993529000","37304509774181300","108864000000000000","0"].map(BigInt);
function binomial(n,k){
 let c=1n;for(let j=1;j<=k;j++)c=c*BigInt(n-j+1)/BigInt(j);return c;
}
const signed=(n,k)=>(k%2?-1n:1n)*binomial(n,k);
const numerator=Array.from({length:12},(_,j)=>rat(signed(11,j)));
let v=A.map(()=>basis(0));
for(let k=1;k<=11;k++){
 const term=simplify(scaleV(intDot(intW,v),83n**BigInt(k)),DW*DA**BigInt(k-1)*10n**BigInt(k));
 for(let j=0;j<=11-k;j++)numerator[k+j]=add(numerator[k+j],mul(term,rat(signed(11-k,j))));
 v=apply(intN,v);
}
if(v.some(x=>x.some(Boolean)))throw Error("too many layers");
numerator.forEach(([x,d],i)=>{
 if(x[0]*numeratorScale!==d*expected[i]||x.slice(1).some(Boolean))throw Error("numerator coefficient "+i);
});
let chain=A.map(()=>basis(0));
for(let k=1;k<10;k++)chain=apply(intA,chain);
const defect=sub(simplify(scaleV(intDot(intW,chain),3628800n),DW*DA**9n),one);
if(!defect[0][0]||defect[0].slice(1).some(Boolean))throw Error("order ten defect");
console.log(JSON.stringify({rational:useRationalNodes,stages:n,layers,conditions:seen.length,numeratorScale:String(numeratorScale),numerator:expected.map(String),
  clearedOrderTenChainDefect:[String(defect[0][0]),String(defect[1])]}));

}
verify(false);
verify(true);
