// Exact outward rational interval arithmetic and rooted-tree vectors.
function build(x,delta,extras,maxOrder){
if(x.length!==136||x.some(v=>!/^[-+]\d+\.\d{77}$/.test(v))) throw Error("bad input");
const Q=10n**80n, abs=x=>x<0n?-x:x, floor=(a,b)=>{if(b<0n){a=-a;b=-b}return a/b-(a%b<0n?1n:0n)},ceil=(a,b)=>-floor(-a,b);
const min=x=>x.reduce((a,b)=>a<b?a:b),max=x=>x.reduce((a,b)=>a>b?a:b);
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-d,b-c];
const mul=([a,b],[c,d])=>{const p=[a*c,a*d,b*c,b*d];return [floor(min(p),Q),ceil(max(p),Q)]};
const gap=([a,b])=>a>0n?a:b<0n?-b:0n;
const div=([a,b],[c,d])=>{if(c<=0n&&d>=0n)throw Error("zero");const p=[[a*Q,c],[a*Q,d],[b*Q,c],[b*Q,d]];return [min(p.map(z=>floor(...z))),max(p.map(z=>ceil(...z)))]};
const of=x=>{const a=BigInt(x.replace(".",""))*10n**3n,d=delta===null?0n:10n**BigInt(80-delta);return [a-d,a+d]};
const one=[Q,Q],zero=[0n,0n], n=16+extras;let off=0;const A=Array.from({length:16},(_,i)=>x.slice(off,off+=i).map(of));if(extras)A.push(x.slice(120).map(of));
const T=[{k:1,kids:[],name:"()"}], W=[], V=[];
for(let k=2;k<=maxOrder;k++){const cap=T.length;
function rec(m,j,v){if(!m){T.push({k,kids:v,name:"("+v.map(i=>T[i].name).join("")+")"});return;}
for(let q=j;q<cap&&T[q].k<=m;q++)rec(m-T[q].k,q,[...v,q]);}rec(k-1,0,[]);}
for(const t of T){let w=Array.from({length:n},(_,j)=>t.kids.reduce((a,i)=>mul(a,V[i][j]),one));W.push(w);V.push(A.map(r=>r.reduce((s,a,i)=>add(s,mul(a,w[i])),zero)));}
return {Q,abs,min,max,add,sub,mul,gap,div,of,one,zero,n,A,T,W,V};
}
module.exports={build};
