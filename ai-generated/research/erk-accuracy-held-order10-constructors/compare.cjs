// Node.js: node compare.cjs Zhang10.txt rklib_fixed_steps.f90
// Inputs: https://raw.githubusercontent.com/dzhang314/rktk/master/methods/Zhang10.txt
// and https://raw.githubusercontent.com/jacobwilliams/rklib/master/src/rklib_fixed_steps.f90
// Output arrays list the step count and signed endpoint errors for exponential,
// logistic, quadrature, and time-dependent affine tests in that order.
const {readFileSync}=require("node:fs");
const lines=s=>s.split(/\r?\n/).map((x,i)=>"L"+i+": "+x).join("\n");

const nkey=(x,i,j)=>x.get('b'+i+j);
function source(s,name,n){
const section=s.split('module procedure '+name)[1].split('end procedure '+name)[0];
const x=new Map([...section.matchAll(/^L\d+:\s+real\(wp\),parameter\s*::\s*(\w+)\s*=\s*([+\-]?[\d.]+(?:[eEdD][+\-]?\d+)?)_wp/gm)].map(m=>[m[1],m[2]]));
const uses=[...section.split('call me%f').slice(1).join('').matchAll(/\b([abc]\d+)(?=\s*\*)/g)].map(m=>m[1]);
return {name,A:Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>nkey(x,i+1,j+1)??'0')),b:Array.from({length:n},(_,i)=>x.get('c'+(i+1))??'0'),c:Array.from({length:n},(_,i)=>i===0?'0':i===n-1?'1':x.get('a'+(i+1))),absent:[...new Set(uses.filter(k=>!x.has(k)))]};
}
const structure=process.argv.includes("--structure");
let methods;
if(structure)methods=JSON.parse(readFileSync(require("node:path").join(__dirname,"methods.json"),"utf8"));
else{
const z=lines(readFileSync(process.argv[2],"utf8"));
const r=lines(readFileSync(process.argv[3],"utf8"));
let x=[...z.matchAll(/^L\d+: (\S+)/gm)].map(m=>m[1]),off=0;
if(x.length!==136)throw Error("Unexpected Zhang coefficient count");
methods=[{name:"Zhang",A:Array.from({length:16},(_,i)=>x.slice(off,off+=i)),b:x.slice(120)},source(r,"rks10",15),source(r,"rkh10",17)];
}
for(const m of methods)if(m.absent?.length||m.c?.some(v=>!v))throw Error("Missing source definitions: "+JSON.stringify(m.absent));
function calc(D,doWork) {
const Q=10n**BigInt(D), mul=(a,b)=>a*b/Q, div=(a,b)=>a*Q/b, abs=a=>a<0n?-a:a, to=x=>Number(x)/Number(Q);
function get(s){let [v,e='0']=s.toLowerCase().split('e'),sgn=v[0]==='-'?-1n:1n; v=v.replace(/^[-+]/,''); let [i,f='']=v.split('.'); let shift=D+Number(e)-f.length;let z=BigInt(i+f);return sgn*(shift>=0?z*10n**BigInt(shift):z/10n**BigInt(-shift));}
const dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0n)/Q, sum=a=>a.reduce((z,x)=>z+x,0n);
let trees=[{g:1n,s:1n,k:1,kids:[]}];const fact=n=>{let a=1n;for(let j=2;j<=n;j++)a*=BigInt(j);return a;};
for(let k=2;k<=11;k++){let cap=trees.length;function rec(m,i,kids,g,s){if(!m){const freq=new Map;for(let j of kids)freq.set(j,1+(freq.get(j)||0));for(let q of freq.values())s*=fact(q);trees.push({k,kids,g:BigInt(k)*g,s});return;}for(let j=i;j<cap&&trees[j].k<=m;j++){let t=trees[j];rec(m-t.k,j,[...kids,j],g*t.g,s*t.s);}}rec(k-1,0,[],1n,1n);}
const masks={all:()=>true,linear:t=>t.degree<=1,autonomousQuadratic:t=>t.degree<=2,nonautonomousLinear:t=>t.stateDegree<=1,nonautonomousQuadratic:t=>t.stateDegree<=2};
for(const t of trees){
 t.degree=Math.max(t.kids.length,...t.kids.map(i=>trees[i].degree));
 t.stateDegree=Math.max(t.kids.filter(i=>trees[i].k>1).length,...t.kids.map(i=>trees[i].stateDegree));
}
const exp=x=>{let t=Q,y=t;for(let k=1n;t;k++) {t=mul(t,x)/k;y+=t;}return y;};
const target=[exp(Q),div(Q,Q+exp(-Q)),Q/11n,(()=>{let a=Q,b=Q;for(let k=3n;b;k+=2n){b/=k;a+=b;}return a;})()]; // y'=1+ty, y(0)=0
return methods.map(M=>{
const A=M.A.map(row=>row.map(get)), b=M.b.map(get), c=A.map(sum), n=b.length, one=b.map(_=>Q), W=[], V=[], defect=[];let L=0,LR=0,MR=0,low=0,chain,bush;
let chainId=0;const filtered=Object.fromEntries(Object.keys(masks).map(k=>[k,{count:0,L2:0,relL2:0,relMax:0,LMax:0}]));
for(const [i,t] of trees.entries()){
 const w=one.map((z,j)=>t.kids.reduce((a,l)=>mul(a,V[l][j]),Q));
 W.push(w);V.push(A.map(row=>dot(row,w))); let z=dot(b,w),r=to(z*t.g-Q),v=to((z-Q/t.g)/t.s);defect.push([r,v]);
 if(t.k<11){low=Math.max(low,Math.abs(r));if(t.k>1&&t.kids.length===1&&t.kids[0]===chainId)chainId=i;}
 else {L+=v*v;LR+=r*r;MR=Math.max(MR,Math.abs(r));if(t.kids.length===1&&t.kids[0]===chainId)chain=r;if(t.kids.length===10)bush=r;
 if(structure)for(const [key,filter] of Object.entries(masks))if(filter(t)){
  let a=filtered[key];a.count++;a.L2+=v*v;a.relL2+=r*r;a.relMax=Math.max(a.relMax,Math.abs(r));a.LMax=Math.max(a.LMax,Math.abs(v));
 }
 }
}
const sim=(N,k)=>{let y=[Q,Q/2n,0n,0n][k], z=0n; const f=(t,y)=> k===0?y:k===1?mul(y,Q-y):k===2?Array.from({length:10}).reduce(a=>mul(a,t),Q):Q+mul(t,y);
for(let j=0;j<N;j++){let jj=BigInt(j),nn=BigInt(N), s=[];for(let i=0;i<n;i++) s.push(f((jj*Q+c[i])/nn,y+dot(A[i],s)/nn));y+=dot(b,s)/nn;}return to(y-target[k]);};
if(structure)for(let m of Object.values(filtered)){m.L2=Math.sqrt(m.L2);m.relL2=Math.sqrt(m.relL2);}
return {name:M.name,n,...(structure?{filtered}:{}),absent:M.absent,clock:M.c?Math.max(...c.map((v,i)=>Math.abs(to(v-get(M.c[i]??'0'))))):null,L2:Math.sqrt(L),relL2:Math.sqrt(LR),relMax:MR,low,chain,bush,sumAbs:to(sum(b.map(abs))),steps:doWork?[32,4080/n,8160/n].map(N=>[N,...Array.from({length:4},(_,k)=>sim(N,k))]):[]};
});}

function floatStudy(){
const vd=new DataView(new ArrayBuffer(8));
function rep(d){
vd.setFloat64(0,d);const bits=vd.getBigUint64(0), e=Number((bits>>52n)&2047n), f=bits&((1n<<52n)-1n);return [(bits>>63n?-1n:1n)*(e===0?f:f+(1n<<52n)), (e===0?-1022:e-1023)-52];
}
const Q=10n**75n;
function fx(d){let [m,e]=rep(d);return e>=0?m*Q*(1n<<BigInt(e)):m*Q/(1n<<BigInt(-e));}
const mul=(a,b)=>a*b/Q;
function exp(x){let y=Q,t=Q;for(let k=1n;t;k++){t=mul(t,x)/k;y+=t;}return y;}
let affine=Q,b=Q;for(let k=3n;b;k+=2n){b/=k;affine+=b;}
const target=[exp(Q), Q*Q/(Q+exp(-Q)), Q/11n, affine];
return [24,53].map(q=> methods.map(M=>{
const rnd=q===24?Math.fround:x=>x;
const st=s=>rnd(Number(s));
const A=M.A.map(v=>v.map(st)),b=M.b.map(st);
const acc=x=>x.reduce((y,z)=>rnd(y+z),0);
const c=M.c?M.c.map(st):M.A.map(v=>{const scale=10n**90n;let x=v.map(s=>{let [a,b]=s.split('.');return BigInt(a+b.padEnd(90,'0'));}).reduce((a,b)=>a+b,0n);return rnd(Number(x)/Number(scale));});
const dot=(u,v)=>acc(u.map((a,i)=>rnd(a*v[i])));
const f=(k,t,y)=>k===0?y:k===1?rnd(y*rnd(1-y)):k===2?Array.from({length:10}).reduce(a=>rnd(a*t),1):rnd(1+rnd(t*y));
const sim=(N,k)=>{
 let h=rnd(1/N),y=[1,.5,0,0][k];
 for(let j=0;j<N;j++){ const t=rnd(j*h),s=[];for(let i=0;i<b.length;i++)s.push(f(k,rnd(t+rnd(c[i]*h)),rnd(y+rnd(h*dot(A[i],s)))));y=rnd(y+rnd(h*dot(b,s)));}
 return Number(fx(y)-target[k])/Number(Q);
};
const exactLeak=Number(b.reduce((a,v)=>a+fx(v),0n)-Q)/Number(Q);
return {name:M.name,exactLeak,tests:[4,8,16,32,4080/b.length].map(N=>[N,...[0,1,2,3].map(k=>sim(N,k))])};
}));
}

console.log(JSON.stringify(structure?calc(73,false):process.argv.includes("--tables")?methods:{fixed64:calc(64,true),fixed73:calc(73,true),binary:floatStudy()},null,2));
