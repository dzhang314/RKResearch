
"use strict";
const F=Array.from({length:10},(_,i)=>i).reduce((a,i)=>(i?a*BigInt(i):a),1n);
function comb(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v;}
function fac(n){let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x;}
function gap(m,d,a,b){
 const p=Array.from({length:d+1},(_,k)=>Array.from({length:k+1},(_,j)=>(k-j)%2?-comb(m,k-j)*(F/fac(j)):comb(m,k-j)*(F/fac(j))));
 const c=Array(2*d+1).fill(0n);
 c[0]=F*F*(a+b)**BigInt(m);
 for(let i=0;i<=d;i++)for(let j=0;j<=d;j++){
  if((i+j)%2)continue;
  const k=(i+j)/2, w=((j+k)%2?1n:-1n)*a**BigInt(k)*b**BigInt(m-k);
  for(let v=0;v<p[i].length;v++)for(let t=0;t<p[j].length;t++)c[v+t]+=w*p[i][v]*p[j][t];
 }
 while(c[0]===0n&&c.length>1)c.shift();
 return c;
}
const unit=2n**40n;
function mulInterval(a,b,x,y){
 if(a>=0n)return [a*x,b*y];
 if(b<=0n)return [a*y,b*x];
 return [a*y,b*y];
}

function negativeOn(c,x,y){
 if ((x+y)%2n) throw Error("nondyadic midpoint");
 const center=(x+y)/2n,radius=(y-x)/2n;
 let coef=[c.at(-1)],scale=1n;
 for(let j=c.length-2;j>=0;j--){
  scale*=unit;
  const next=Array(coef.length+1).fill(0n);
  for(let k=0;k<coef.length;k++){next[k]+=center*coef[k];next[k+1]+=radius*coef[k];}
  next[0]+=c[j]*scale;coef=next;
 }
 return coef[0]+coef.slice(1).reduce((r,c)=>r+(c<0n?-c:c),0n)<0n;
}
function tail(c,x){
 return c.map((_,i)=>c.slice(i).reduce((a,v,j)=>a+v*comb(i+j,i)*x**BigInt(j),0n)).every(x=>x<0n);
}

// Enclose the exact translated polynomial on x/unit <= r <= y/unit.
function centeredBounds(c,x,y){
 const center=(x+y)/2n,radius=(y-x)/2n;
 let e=[c.at(-1)],scale=1n;
 for(let j=c.length-2;j>=0;j--){
  scale*=unit;
  const n=Array(e.length+1).fill(0n);
  for(let k=0;k<e.length;k++){n[k]+=center*e[k];n[k+1]+=radius*e[k];}
  n[0]+=c[j]*scale;e=n;
 }
 e=e.map(v=>v*unit**BigInt(18-c.length+1));
 const t=e.slice(1).reduce((s,v)=>s+(v<0n?-v:v),0n);
 return [e[0]-t,e[0]+t];
}
// At y=a/b, the scaled squared-modulus gap is c(r)+u(r)*k+v*k^2.
// Here r is the reciprocal diagonal and k is the degree-ten numerator coefficient.
function A10(a,b){
 const m=10, c=gap(m,9,a,b);
 if(c.length!==19)throw Error("unexpected constant factor");
 const u=Array(9).fill(0n);
 for(let k=0;k<=8;k+=2){
  const t=2n*F*a**BigInt(5+k/2)*b**BigInt(5-k/2)*(k%4?-1n:1n);
  for(let j=0;j<=k;j++)u[j]+=t*comb(10,k-j)*(k-j&1?-1n:1n)*(F/fac(j));
 }
 return [c,u,-F*F*a**10n];
}
// Close the open endpoint r=0 using a factored strict sign at k=1.
function certNearZero(polys){
 const [c,u,v]=polys,g=c.map((x,i)=>x+(u[i]??0n)+(i===0?v:0n));if(g[0]!==0n)throw Error("zero contact");
 const d=[...u];d[0]+=2n*v;
 const X=unit/256n;
 return negativeOn(g.slice(1),0n,X)&&negativeOn(d.map(x=>-x),0n,X);
}
// Bound the linear term by its values at k=+-1 and discard the nonpositive square.
function certTail(polys){
 const [c,u,v]=polys;
 return [-1n,1n].every(sign=>tail(c.map((x,i)=>x+sign*(u[i]??0n)),128n));
}
function coversA(rows){
 const todo=[[-1024n,1024n,0]];
 while(todo.length){
  const [x,y,d]=todo.pop();
  const closest=x>0n?x:y<0n?y:0n;
  if(rows.some(([q,l,h,v])=>q*1048576n+1024n*[l*x,h*x,l*y,h*y].reduce((a,b)=>a>b?a:b)+v*closest*closest<0n))continue;
  if(d===10)return false;
  const mid=(x+y)/2n;todo.push([mid,y,d+1],[x,mid,d+1]);
 }
 return true;
}
function run(){
 const grid=[[1,64],[1,32],[1,16],[1,8],[1,4],[3,8],[1,2],[3,4],[1,1],[5,4],[3,2],[2,1],[5,2],[3,1],[4,1],[6,1],[8,1],[12,1],[16,1],[24,1],[32,1],[64,1],[128,1],[256,1],[512,1]];
 const cs=grid.map(([a,b])=>A10(BigInt(a),BigInt(b)));
 const nz=certNearZero(cs[14]),nt=certTail(cs[8]);if(!nz||!nt)throw Error("endpoints");
 const todo=[[unit/256n,128n*unit,0]];
 let boxes=0,maxDepth=0;
 while(todo.length){
  const [x,y,k]=todo.pop();
  const rows=cs.map(([c,u,v])=>[centeredBounds(c,x,y)[1],...centeredBounds(u,x,y),v*unit**18n]);
  if(coversA(rows)){boxes++;maxDepth=Math.max(maxDepth,k);continue;}
  if(k>22)return {stuck:[Number(x)/Number(unit),Number(y)/Number(unit)],boxes,maxDepth};
  const mid=(x+y)/2n;todo.push([mid,y,k+1],[x,mid,k+1]);
 }
 return {boxes,maxDepth,nz,nt};
}
const outcome=run();
if(outcome.boxes!==100||outcome.maxDepth!==16||!outcome.nz||!outcome.nt) throw Error("incomplete covering");
console.log(JSON.stringify(outcome));
