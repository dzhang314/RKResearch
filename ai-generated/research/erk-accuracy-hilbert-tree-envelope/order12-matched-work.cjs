
function parseFeagin(raw){
 const by=raw.split(/\r?\n/), A=Array.from({length:25},()=>Array(25).fill("0")),b=Array(25),c=Array(25);
 let key="";
 for(const ln of by){if(/c\[k\]/.test(ln))key="c";if(/b\[k\]/.test(ln))key="b";if(/A\[k,j\]/.test(ln))key="A";
  const t=ln.trim().split(/\s+/);if(!/^\d+$/.test(t[0]))continue;
  if(key==="c"&&t.length===2)c[+t[0]]=t[1];if(key==="b"&&t.length===2)b[+t[0]]=t[1];
  if(key==="A"&&t.length===3)A[+t[0]][+t[1]]=t[2];
 }
 if(b.filter(Boolean).length!==25||c.filter(Boolean).length!==25)throw Error("Feagin parse");
 return {A,b,c};
}
function parseOno(raw){
 const m=raw.match(/module procedure rko129\b([\s\S]*?)end procedure rko129\b/i);if(!m)throw Error("Ono block");
 const o=new Map();for(const l of m[1].split(/\r?\n/)){let r=l.match(/::\s*([abc]\d+)\s*=\s*([^!]+)/i);if(r)o.set(r[1],r[2].replaceAll(/\s|_wp/gi,""));}
 const A=Array.from({length:25},()=>Array(25).fill("0")),b=Array(25),c=Array(25).fill("1");c[0]="0";
 for(let i=1;i<=25;i++){b[i-1]=o.get("c"+i);if(o.has("a"+i))c[i-1]=o.get("a"+i);for(let j=1;j<i;j++){let z=o.get("b"+i+j);if(z==null)throw Error("Ono coefficient "+i+" "+j);A[i-1][j-1]=z;}}
 for(let i=26;i<=29;i++)if(+o.get("c"+i)!==0)throw Error("Cannot trim companion-only stages");
 return {A,b,c};
}

const DIGITS=+(process.env.DIGITS||90), S=10n**BigInt(DIGITS);
const mul=(a,b)=>a*b/S;
function fx(v){let z=v.match(/^([+-]?)(\d*)(?:\.(\d*))?(?:e([+-]?\d+))?$/i);if(!z)throw Error(v);let d=z[3]??"";let x=BigInt(z[1]+(z[2]||"0")+d),e=DIGITS-d.length+(+(z[4]??0));return e>=0?x*10n**BigInt(e):x/10n**BigInt(-e);}
const rec=(A,b,c)=>({A:A.map(row=>row.map((v,j)=>[j,fx(v)]).filter(q=>q[1])),b:b.map(fx),c:c.map(fx)});
const trees=[{k:[],g:1,f:1,s:1}],book=[[],[0]],fact=[1];for(let i=1;i<=13;i++)fact.push(i*fact.at(-1));
for(let n=2;n<=13;n++){
 const lim=trees.length,out=[];
 function gen(j,g,k){if(!g){let f=n,s=1,m=0,p=-1;for(let u of k){f*=trees[u].f;s*=trees[u].s;if(u!==p)m=0;s*=++m;p=u;}out.push(trees.length);trees.push({k,g:n,f,s});return;}
 for(let i=j;i<lim&&trees[i].g<=g;i++)gen(i,g-trees[i].g,[...k,i]);}
 gen(0,n-1,[]);book.push(out);
}
function score(d){
 const {A,b,c}=rec(d.A,d.b,d.c), V=[],g=Array(13).fill(0),m=Array(14).fill(0);
 let ll=0,l2=0,l1=0,rl2=0,rr=0,chain=0;
 for(let i=0;i<trees.length;i++){
  let {k,f,s,g:n}=trees[i], P=A.map((_,j)=>k.reduce((v,u)=>mul(v,V[u][j]),S));
  const r=Number(b.reduce((x,y,j)=>x+mul(y,P[j]),0n)-S/BigInt(f))/Number(S);
  m[n]=Math.max(m[n],Math.abs(r)); 
  if(n===13){let e=r/s;ll=Math.max(ll,Math.abs(e));l1+=Math.abs(e);l2+=e*e;rr=Math.max(rr,Math.abs(r*f));rl2+=(r*f)**2;g[k.length]+=e*e*s/k.map(u=>trees[u].arity??1).reduce((a,b)=>a*b,1)/fact[k.length];if(f===fact[13])chain=e;}
  if(n<13)V.push(A.map(r=>r.reduce((s,[j,x])=>s+mul(x,P[j]),0n)));
  trees[i].arity=k.map(u=>trees[u].arity).reduce((a,b)=>a*b,1)*fact[k.length];
 }
 let clocks=Math.max(...A.map((row,i)=>Math.abs(Number(row.reduce((s,[j,x])=>s+x,0n)-c[i])/Number(S))));
 return {maxBelow:Math.max(...m.slice(1,13)),max:m[13],L1:l1,L2:Math.sqrt(l2),Linf:ll,relL2:Math.sqrt(rl2),relMax:rr,hilbert:g.reduce((s,v)=>s+Math.sqrt(v),0),chain,clocks};
}

const fs=require("node:fs");
function fraction(s){let [a,b="1"]=s.split("/");return BigInt(a)*S/BigInt(b);}
function dec(v){let s=(v<0n?-v:v).toString().padStart(DIGITS+1,"0");return (v<0n?"-":"")+s.slice(0,-DIGITS)+"."+s.slice(-DIGITS);}
function parseUpper(raw){let t=JSON.parse(raw);if(t.order!==12||t.stageCount!==20)throw Error("upper metadata");let mid=([a,b])=>(fraction(a)+fraction(b))/2n;let A=t.A.map((r,i)=>{if(r.length!==i)throw Error("upper row");return r.map(mid)}),b=t.b.map(mid),c=A.map(r=>r.reduce((x,y)=>x+y,0n));return {A:A.map(r=>r.map(dec)),b:b.map(dec),c:c.map(dec)};}
function loadMethods(paths){return [parseFeagin(fs.readFileSync(paths[0],"utf8")),parseOno(fs.readFileSync(paths[1],"utf8")),parseUpper(fs.readFileSync(paths[2],"utf8"))];}
if(book[13].length!==12486||trees.length-book[13].length!==7813)throw Error("tree census");
function exp(x){let t=S,y=S;for(let k=1;k<=170;k++){t=mul(t,x)/BigInt(k);y+=t;if(!t)break;}return y;}
function trig(x,cos){let t=cos?S:x,s=t,xx=mul(x,x);for(let j=1;j<110;j++){let k=2*j+(cos?0:1);t=-mul(t,xx)/BigInt(k*(k-1));s+=t;if(!t)break;}return s;}
const M=[
 {key:"Kaps k=4",T:1,init:[1,1],exact:()=>[exp(-2n*S),exp(-S)],rhs:(t,[x,z])=>{let v=mul(z,z);return [-2n*x-4n*(x-v),x-z-v]},rhs64:(t,[x,z])=>[-2*x-4*(x-z*z),x-z-z*z]},
 {key:"compartment cascade N=12",T:1,init:[1,...Array(11).fill(0)],exact:()=>{let p=[exp(-2n*S)];for(let j=1;j<11;j++)p.push(2n*p[j-1]/BigInt(j));return [...p,S-p.reduce((x,y)=>x+y,0n)]},rhs:(t,y)=>[-2n*y[0],...y.slice(1,-1).map((v,j)=>2n*(y[j]-v)),2n*y[10]],rhs64:(t,y)=>[-2*y[0],...y.slice(1,-1).map((v,j)=>2*(y[j]-v)),2*y[10]]},
 {key:"DETEST A3 phase=0",T:2,init:[1],exact:()=>[exp(trig(2n*S,false))],rhs:(t,[x])=>[mul(x,trig(t,true))],rhs64:(t,[x])=>[x*Math.cos(t)]},
 {key:"forced Riccati",T:1,init:[1],exact:()=>[S/2n+trig(S,false)],rhs:(t,[x])=>{let z=S*S/(S+t),w=z+trig(t,false);return [mul(w,w)-mul(x,x)-mul(z,z)+trig(t,true)]},rhs64:(t,[x])=>{let z=1/(1+t),w=z+Math.sin(t);return [w*w-x*x-z*z+Math.cos(t)]}},
 {key:"Prothero-Robinson k=32",T:1,init:[1],exact:()=>[trig(S,true)],rhs:(t,[x])=>[-trig(t,false)-32n*(x-trig(t,true))],rhs64:(t,[x])=>[-Math.sin(t)-32*(x-Math.cos(t))]}
];
function fromDouble(x){if(!Number.isFinite(x))throw Error("nonfinite");let b=new DataView(new ArrayBuffer(8));b.setFloat64(0,x);let v=b.getBigUint64(0),e=Number(v>>52n&2047n),m=v&((1n<<52n)-1n);if(e)m+=1n<<52n;let k=(e||1)-1023-52;let a=k>=0?(m<<BigInt(k))*S:m*S/(1n<<BigInt(-k));return v>>63n?-a:a;}
function simulate(d,m,work,low){
 const a=rec(d.A,d.b,d.c),s=a.b.length,N=work/s; a.c=a.A.map(row=>row.reduce((p,[j,v])=>p+v,0n));
 if(!Number.isInteger(N))throw Error("work");
 let h=BigInt(m.T)*S/BigInt(N),y=m.init.map(x=>BigInt(x)*S);
 if(low){let A=d.A.map(row=>row.map((v,j)=>[j,Number(v)]).filter(q=>q[1])),b=d.b.map(Number),c=A.map(r=>r.reduce((x,[j,v])=>x+v,0)),h=m.T/N;let y=m.init.slice();
  for(let i=0;i<N;i++){let K=[];for(let j=0;j<s;j++){let z=y.map((v,k)=>v+h*A[j].reduce((p,[l,x])=>p+x*K[l][k],0));K.push(m.rhs64((i+c[j])*h,z));}y=y.map((v,k)=>v+h*b.reduce((p,x,j)=>p+x*K[j][k],0));}return y.map(fromDouble);
 }
 for(let i=0;i<N;i++){let K=[];for(let j=0;j<s;j++){let z=y.map((v,k)=>v+mul(h,a.A[j].reduce((p,[l,x])=>p+mul(x,K[l][k]),0n)));K.push(m.rhs(BigInt(i)*h+mul(a.c[j],h),z));}y=y.map((v,k)=>v+mul(h,a.b.reduce((p,x,j)=>p+mul(x,K[j][k]),0n)));}
 return y;
}
function err(x,y){return Math.sqrt(x.reduce((s,v,i)=>s+(Number(v-y[i])/Number(S))**2,0)/x.length)}
module.exports={loadMethods,M,simulate,err,fromDouble,S,mul};
if(require.main===module){
const D=loadMethods(process.argv.slice(2));
const scores=D.map(score);
const res={digits:DIGITS,scores,models:M.map(m=>({key:m.key,horizon:m.T,rows:[1600,3200,6400].map(w=>({work:w,methods:D.map(d=>({steps:w/d.b.length,high:err(simulate(d,m,w,false),m.exact()),binary64:err(simulate(d,m,w,true),m.exact())}))}))}))};
console.log(JSON.stringify(res,null,2));
}
