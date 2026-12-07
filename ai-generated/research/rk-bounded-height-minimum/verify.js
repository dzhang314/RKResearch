// Exact arithmetic, dependency-free ES2020.
function check(x,msg){if(!x)throw Error(msg||"assertion failed");}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
function q(a,b=1n){if(Array.isArray(a))return a;a=BigInt(a);b=BigInt(b);check(b!==0n,"division");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const qa=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),qn=a=>q(-a[0],a[1]),qs=(a,b)=>qa(a,qn(b)),qm=(a,b)=>q(a[0]*b[0],a[1]*b[1]),qd=(a,b)=>q(a[0]*b[1],a[1]*b[0]),qe=(a,b)=>a[0]===b[0]&&a[1]===b[1],qc=(a,b)=>{const t=a[0]*b[1]-b[0]*a[1];return t<0n?-1:t>0n?1:0;},qab=a=>a[0]<0n?qn(a):a;
const Q={z:q(0),o:q(1),from:q,a:qa,n:qn,m:qm,inv:x=>qd(q(1),x),eq:qe};
function prime(p){const from=x=>((Number(x)%p)+p)%p;return{z:0,o:1,from,a:(a,b)=>from(a+b),n:a=>from(-a),m:(a,b)=>from(a*b),inv:a=>{for(let b=1;b<p;b++)if(from(a*b)===1)return b;throw Error("noninvertible");},eq:(a,b)=>a===b};}
function sum(F,arr){return arr.reduce((a,b)=>F.a(a,b),F.z);}
function dot(F,a,b){return sum(F,a.map((x,i)=>F.m(x,b[i])));}
function mv(F,A,v){return A.map(r=>dot(F,r,v));}
function had(F,a,b){return a.map((x,i)=>F.m(x,b[i]));}
function zeros(F,n,m=n){return Array.from({length:n},()=>Array(m).fill(F.z));}
class Basis{
 constructor(F,n){this.F=F;this.n=n;this.b=[];this.p=[];}
 red(vec){let v=vec.slice(),F=this.F;for(let k=0;k<this.b.length;k++){const x=v[this.p[k]];if(!F.eq(x,F.z))v=v.map((z,i)=>F.a(z,F.n(F.m(x,this.b[k][i]))));}return v;}
 add(vec){let v=this.red(vec),F=this.F;const p=v.findIndex(x=>!F.eq(x,F.z));if(p<0)return false;const inv=F.inv(v[p]);v=v.map(x=>F.m(x,inv));this.b.push(v);this.p.push(p);return true;}
 contains(v){return this.red(v).every(x=>this.F.eq(x,this.F.z));}
}
let seed=20261207;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}

// Independent direct vector-space calculations versus row-partition recurrence.
function spaces(F,B,H){const n=B.length;let V=new Basis(F,n),E=new Basis(F,n);V.add(Array(n).fill(F.o));E.add(Array(n).fill(F.o));const out=[[V,E]];
 for(let h=1;h<=H;h++){const gen=V.b.map(v=>mv(F,B,v)),exact=E.b.map(v=>mv(F,B,v));V=new Basis(F,n);V.add(Array(n).fill(F.o));
 for(let j=0;j<V.b.length;j++)for(const g of gen)V.add(had(F,V.b[j],g));
 E=new Basis(F,n);for(const v of exact)for(const w of V.b)E.add(had(F,v,w));out.push([V,E]);}
 return out;
}
function partitions(F,B,b,H){const n=B.length,P=[[Array.from({length:n},(_,i)=>i)]],R=[[]],active=[[true]];
 for(let h=1;h<=H;h++){let groups=[],rows=[];for(let i=0;i<n;i++){let r=P[h-1].map(D=>sum(F,D.map(j=>B[i][j]))),j=rows.findIndex(v=>v.every((x,k)=>F.eq(x,r[k])));if(j<0){j=rows.length;rows.push(r);groups.push([]);}groups[j].push(i);}P.push(groups);R.push(rows);active.push(rows.map(r=>r.some((x,d)=>active[h-1][d]&&!F.eq(x,F.z))));}
 return{P,R,active,output:P[H].map(C=>sum(F,C.map(i=>b[i])))};
}
function checkSpaces(F,B,b,H){const d=partitions(F,B,b,H),S=spaces(F,B,H),n=B.length;for(let h=0;h<=H;h++){
 let [V,E]=S[h];check(V.b.length===d.P[h].length,"V dim");check(E.b.length===d.active[h].filter(Boolean).length,"E dim");
 for(let j=0;j<d.P[h].length;j++){const v=Array.from({length:n},(_,i)=>d.P[h][j].includes(i)?F.o:F.z);check(V.contains(v),"V indicator");check(E.contains(v)===d.active[h][j],"E indicator");receipt.indicators+=2;}
 check(E.b.some(v=>!F.eq(dot(F,b,v),F.z))===d.P[h].some((C,j)=>d.active[h][j]&&!F.eq(sum(F,C.map(i=>b[i])),F.z)),"active output");
 receipt.spaces++;
 }return d;
}
function schedule(F,d){const {P,R,output}=d,H=P.length-1,labels=[],ids=P.map((G,h)=>G.map((C,c)=>{labels.push([h,c]);return labels.length-1;})),bit=j=>1n<<BigInt(j),pre=[],closure=[];
 for(const [h,c] of labels){pre.push(h?R[h][c].reduce((m,x,j)=>F.eq(x,F.z)?m:m|bit(ids[h-1][j]),0n):0n);closure.push(P.slice(0,h+1).reduce((m,G,k)=>m|bit(ids[k][G.findIndex(C=>C.includes(P[h][c][0]))]),0n));}
 const goal=output.reduce((m,x,c)=>F.eq(x,F.z)?m:m|bit(ids[H][c]),0n),queue=[0n],parents=new Map([[0n,null]]);let final=null;
 for(let j=0;j<queue.length;j++){const s=queue[j];if((s&goal)===goal){final=s;break;}for(let l=0;l<labels.length;l++){if((s&pre[l])!==pre[l])continue;const u=s|closure[l];if(u===s||parents.has(u))continue;parents.set(u,[s,l]);queue.push(u);}}
 check(final!==null,"schedule exhausted");let seq=[];while(final!==0n){let [p,l]=parents.get(final);seq.unshift(l);final=p;}
 const n=Math.max(1,seq.length),N=zeros(F,n),w=Array(n).fill(F.z),rep=new Map();
 seq.forEach((l,i)=>{const [h,c]=labels[l];if(h)for(let j=0;j<R[h][c].length;j++)if(!F.eq(R[h][c][j],F.z)){const k=rep.get(ids[h-1][j]);check(k!==undefined&&k<i,"bad predecessor");N[i][k]=F.a(N[i][k],R[h][c][j]);}
 for(let j=0;j<labels.length;j++)if((closure[l]&bit(j))&&!rep.has(j))rep.set(j,i);});
 output.forEach((x,c)=>{if(!F.eq(x,F.z)){const k=rep.get(ids[H][c]);check(k!==undefined,"missing output");w[k]=F.a(w[k],x);}});
 receipt.schedules++;receipt.searchStates+=parents.size;return{N,w,n};
}
function joint(F,B,N){const r=B.length,s=N.length,J=zeros(F,r+s);for(let i=0;i<r;i++)for(let j=0;j<r;j++)J[i][j]=B[i][j];for(let i=0;i<s;i++)for(let j=0;j<s;j++)J[r+i][r+j]=N[i][j];return J;}
function match(F,B,b,N,w,H){const V=spaces(F,joint(F,B,N),H)[H][0];for(const v of V.b){check(F.eq(dot(F,b,v.slice(0,B.length)),dot(F,w,v.slice(B.length))),"matched output");receipt.outputChecks++;}}
function possibleWeights(F,B,b,N,H){const V=spaces(F,joint(F,B,N),H)[H][0],s=N.length,coeff=new Basis(F,s),aug=new Basis(F,s+1);for(const v of V.b){const row=v.slice(B.length);coeff.add(row);aug.add(row.concat([dot(F,b,v.slice(0,B.length))]));}return coeff.b.length===aug.b.length;}
function brute(F,p,B,b,H,n){const N=zeros(F,n),edges=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)edges.push([i,j]);let exists=false;function visit(k){if(k===edges.length){receipt.bruteMatrices++;if(possibleWeights(F,B,b,N,H))exists=true;return;}const [i,j]=edges[k];for(let x=0;x<p&&!exists;x++){N[i][j]=x;visit(k+1);}}visit(0);return exists;}
function scalar(F,B,b,N){let v=Array(B.length).fill(F.o),c=[];for(let k=0;k<N;k++){c.push(dot(F,b,v));v=mv(F,B,v);}let n=1;for(let k=0;k<c.length;k++)if(!F.eq(c[k],F.z))n=k+1;const A=zeros(F,n);for(let i=1;i<n;i++)A[i][i-1]=F.o;const w=Array.from({length:n},(_,i)=>F.a(c[i]??F.z,F.n(c[i+1]??F.z)));v=Array(n).fill(F.o);for(let k=0;k<N;k++){check(F.eq(dot(F,w,v),c[k]),"scalar comparator");v=mv(F,A,v);receipt.scalarChecks++;}return n;}
const receipt={spaces:0,indicators:0,schedules:0,searchStates:0,outputChecks:0,bruteMatrices:0,bruteCases:0,diagonalCases:0,scalarChecks:0,examples:[]};
for(const p of [2,3,5,7]){
 const F=prime(p);for(let test=0;test<12;test++){const s=1+rnd(4),H=1+rnd(4),B=Array.from({length:s},()=>Array.from({length:s},()=>rnd(p))),b=Array.from({length:s},()=>rnd(p));const d=checkSpaces(F,B,b,H),a=schedule(F,d);match(F,B,b,a.N,a.w,H);scalar(F,B,b,H+1);if(p<=3&&test<6){for(let n=1;n<a.n&&n<=4;n++)check(!brute(F,p,B,b,H,n),"smaller ERK");if(a.n<=4)check(brute(F,p,B,b,H,a.n),"minimum target not found");receipt.bruteCases++;}}
}
for(let test=0;test<12;test++){const F=Q,s=1+rnd(4),H=1+rnd(3),B=Array.from({length:s},()=>Array.from({length:s},()=>q(rnd(7)-3,1+rnd(3)))),b=Array.from({length:s},()=>q(rnd(5)-2,1+rnd(3)));const d=checkSpaces(F,B,b,H),a=schedule(F,d);match(F,B,b,a.N,a.w,H);scalar(F,B,b,H+1);}
for(const F of [Q,prime(3),prime(5),prime(7)])for(let m=1;m<=3;m++)for(let H=0;H<=4;H++){
 const alpha=Array.from({length:m},(_,i)=>F.from(i+1));if(alpha.some(a=>F.eq(a,F.z))||alpha.some((a,i)=>alpha.slice(0,i).some(b=>F.eq(a,b))))continue;
 // Duplicate/cancelled group, plus zero-weight and nonzero zero diagonal cases.
 const all=alpha.concat([alpha[0],F.z]),b=alpha.map(()=>F.o).concat([F.z,F.o]),B=zeros(F,all.length);all.forEach((a,i)=>B[i][i]=a);
 const d=checkSpaces(F,B,b,H),a=schedule(F,d);check(a.n===1+m*H,"diagonal sharp");match(F,B,b,a.N,a.w,H);scalar(F,B,b,H+1);receipt.diagonalCases++;
}
for(let H=1;H<=6;H++){const F=Q,B=[[q(1),q(0)],[q(0),q(-1)]],b=[q(1,2),q(1,2)],d=checkSpaces(F,B,b,H),a=schedule(F,d),s=scalar(F,B,b,H+1);check(a.n===2*H+1&&s===(H%2?H:H+1),"nonlinear example");match(F,B,b,a.N,a.w,H);receipt.examples.push({height:H,stages:a.n,scalar:s});}
for(const p of [4,6,8,9])for(let k=0;k<5;k++){const F=prime(p),B=Array.from({length:3},()=>Array.from({length:3},()=>rnd(p))),b=Array.from({length:3},()=>rnd(p));scalar(F,B,b,7);}
console.log(JSON.stringify(receipt,null,2));
