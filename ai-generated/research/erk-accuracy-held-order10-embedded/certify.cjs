// node certify.cjs Zhang10.txt
// Source: https://raw.githubusercontent.com/dzhang314/rktk/master/methods/Zhang10.txt
// Enclose every operation in a rational interval with denominator 10^80.
// Parenthesis encodings represent rooted trees; each pair is one vertex.

function certify(x, delta=20, extras=0){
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
for(let k=2;k<=9;k++){const cap=T.length;
function rec(m,j,v){if(!m){T.push({k,kids:v,name:"("+v.map(i=>T[i].name).join("")+")"});return;}
for(let q=j;q<cap&&T[q].k<=m;q++)rec(m-T[q].k,q,[...v,q]);}rec(k-1,0,[]);}
for(const t of T){let w=Array.from({length:n},(_,j)=>t.kids.reduce((a,i)=>mul(a,V[i][j]),one));W.push(w);V.push(A.map(r=>r.reduce((s,a,i)=>add(s,mul(a,w[i])),zero)));}
const f=a=>Number(a)/Number(Q);
return [9].map(k=>{
const M=W.filter((_,i)=>T[i].k<=k).map(w=>w.slice()), rows=M.map((_,i)=>i), cols=M[0].map((_,i)=>i);
let l=0,pg=Q;
for(;l<Math.min(M.length,n);l++){
let best=0n, ir, jc;
for(let i=l;i<M.length;i++)for(let j=l;j<n;j++){const g=gap(M[i][j]);if(g>best){best=g;ir=i;jc=j;}}
if(!best)break;
pg=min([pg,best]);[M[ir],M[l]]=[M[l],M[ir]];[rows[ir],rows[l]]=[rows[l],rows[ir]];
for(const r of M)[r[jc],r[l]]=[r[l],r[jc]];[cols[jc],cols[l]]=[cols[l],cols[jc]];
for(let i=l+1;i<M.length;i++){const q=div(M[i][l],M[l][l]);for(let j=l+1;j<n;j++)M[i][j]=sub(M[i][j],mul(q,M[l][j]));}
}
return {k,rank:l,minPivot:f(pg),rows:l===n?rows.slice(0,l).map(i=>T[i].name):undefined};
});
}

function near(x, delta=20, extras=0){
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
for(let k=2;k<=9;k++){const cap=T.length;
function rec(m,j,v){if(!m){T.push({k,kids:v,name:"("+v.map(i=>T[i].name).join("")+")"});return;}
for(let q=j;q<cap&&T[q].k<=m;q++)rec(m-T[q].k,q,[...v,q]);}rec(k-1,0,[]);}
for(const t of T){let w=Array.from({length:n},(_,j)=>t.kids.reduce((a,i)=>mul(a,V[i][j]),one));W.push(w);V.push(A.map(r=>r.reduce((s,a,i)=>add(s,mul(a,w[i])),zero)));}
const f=a=>Number(a)/Number(Q);
return [8].map(k=>{
const M=W.filter((_,i)=>T[i].k<=k).map(w=>w.slice()), rows=M.map((_,i)=>i), cols=M[0].map((_,i)=>i);
let l=0,pg=Q;
for(;l<15;l++){
let best=0n, ir, jc;
for(let i=l;i<M.length;i++)for(let j=l;j<n;j++){const g=gap(M[i][j]);if(g>best){best=g;ir=i;jc=j;}}
if(!best)break;
pg=min([pg,best]);[M[ir],M[l]]=[M[l],M[ir]];[rows[ir],rows[l]]=[rows[l],rows[ir]];
for(const r of M)[r[jc],r[l]]=[r[l],r[jc]];[cols[jc],cols[l]]=[cols[l],cols[jc]];
for(let i=l+1;i<M.length;i++){const q=div(M[i][l],M[l][l]);for(let j=l+1;j<n;j++)M[i][j]=sub(M[i][j],mul(q,M[l][j]));}
}

if(l!==15||n!==16)throw Error("need 15 pivots");
let d=Array.from({length:n},()=>zero);d[cols[15]]=one;
for(let i=14;i>=0;i--)d[cols[i]]=div(sub(zero,cols.slice(i+1).reduce((s,j,z)=>add(s,mul(M[i][i+1+z],d[j])),zero)),M[i][i]);
const res=W.map(w=>w.reduce((s,v,i)=>add(s,mul(v,d[i])),zero));
const mag=([a,b])=>max([abs(a),abs(b)]);
const m=ks=>f(max(res.filter((_,i)=>T[i].k===ks).map(mag)));
const read=name=>res[T.findIndex(t=>t.name===name)].map(f);
return {k,rank:l,minPivot:f(pg),normL1:d.reduce((s,v)=>s+f(mag(v)),0),free:cols[15]+1,d:d.map(v=>v.map(f)),maxByOrder:Array.from({length:9},(_,i)=>m(i+1)),chain9:read("(".repeat(9)+")".repeat(9)),bush9:read("("+"()".repeat(8)+")")};

});
}

function fixture(x, delta=20, extras=0){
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
for(let k=2;k<=10;k++){const cap=T.length;
function rec(m,j,v){if(!m){T.push({k,kids:v,name:"("+v.map(i=>T[i].name).join("")+")"});return;}
for(let q=j;q<cap&&T[q].k<=m;q++)rec(m-T[q].k,q,[...v,q]);}rec(k-1,0,[]);}
for(const t of T){let w=Array.from({length:n},(_,j)=>t.kids.reduce((a,i)=>mul(a,V[i][j]),one));W.push(w);V.push(A.map(r=>r.reduce((s,a,i)=>add(s,mul(a,w[i])),zero)));}
const f=a=>Number(a)/Number(Q);

if(delta!==null||extras)throw Error("point check");
const I=[2,9,10,13,14];
// Deliberately make the five clocks identical: only A[14][0] moves.
const sum=r=>r.reduce(add,zero);
if(I.slice(0,-1).some(i=>sum(A[i])[0]!==sum(A[2])[0]))throw Error("clock group changed");
const shift=sum(A[2])[0]-sum(A[14])[0];
if(shift!==-2000n)throw Error("unexpected clock shift");
A[14][0]=add(A[14][0],[shift,shift]);
// Refresh rooted-tree vectors on synchronized clocks.
W.length=0;V.length=0;
for(const t of T){let w=Array.from({length:n},(_,j)=>t.kids.reduce((a,i)=>mul(a,V[i][j]),one));W.push(w);V.push(A.map(r=>r.reduce((s,a,i)=>add(s,mul(a,w[i])),zero)));}
const ds=[-999722261312325018n,3280604518472961n,6710317840371263n,-10268661046519206n,1000000000000000000n];
const dd=ds.map(v=>[v*10n**62n,v*10n**62n]);
if(ds.reduce((a,b)=>a+b,0n)!==0n)throw Error("nonzero same-clock sum");
const res=W.map(w=>I.reduce((s,j,i)=>add(s,mul(dd[i],w[j])),zero));
const g=x=>max(x.map(abs));
const lower=max(res.filter((_,i)=>T[i].k<=8).map(g));
const tree9=T.findIndex(t=>t.name==="(".repeat(9)+")".repeat(9));
const bush11=I.reduce((s,j,i)=>add(s,mul(dd[i],Array.from({length:10}).reduce(q=>mul(q,sum(A[j])),one))),zero);
const b=x.slice(120).map(of);
const quadrature=A.reduce((s,a,j)=>add(s,mul(b[j],Array.from({length:10}).reduce(q=>mul(q,sum(a)),one))),zero);
const qDefect=sub(mul([11n*Q,11n*Q],quadrature),one);
if(lower>10n**61n||gap(res[tree9])<10n**75n||gap(qDefect)<10n**75n||gap(bush11)!==0n)throw Error("fixture check failed");
return {lower:f(lower),chain9:res[tree9].map(f),bush11:bush11.map(f),relativeQuadratureDefect:qDefect.map(f)};
}

function run(x) {
const base=certify(x,11,0)[0], endpoint=certify(x,11,1)[0];
if(base.rank!==16 || endpoint.rank!==17 || Math.min(base.minPivot,endpoint.minPivot)<9e-5)throw Error("rank certificate failed");
return {base,endpoint,near:near(x,null,0)[0],fixture:fixture(x,null)};
}

const x=require("node:fs").readFileSync(process.argv[2],"utf8").trim().split(/\s+/);
console.log(JSON.stringify(run(x),null,2));
