const text = (message) => console.log(message);
// Independent BigInt check of the generic two-lift construction. No symbolic fitter.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
// Exact arithmetic in Q(sqrt(5)); r=0 is the rational case.
class Q {
 static radicand=5n;
 constructor(a,b=1n,r=0n) {
  a=BigInt(a);b=BigInt(b);r=BigInt(r);if(!b)throw Error("zero denominator");
  if(b<0n){a=-a;b=-b;r=-r;} const d=gcd(gcd(a,r),b);this.a=a/d;this.b=b/d;this.r=r/d;
 }
 add(t){return new Q(this.a*t.b+t.a*this.b,this.b*t.b,this.r*t.b+t.r*this.b)}
 sub(t){return new Q(this.a*t.b-t.a*this.b,this.b*t.b,this.r*t.b-t.r*this.b)}
 mul(t){return new Q(this.a*t.a+Q.radicand*this.r*t.r,this.b*t.b,this.a*t.r+this.r*t.a)}
 div(t){
  if(!t.r)return new Q(this.a*t.b,this.b*t.a,this.r*t.b);
  return this.mul(new Q(t.a*t.b,t.a*t.a-Q.radicand*t.r*t.r,-t.r*t.b));
 }
 pow(k){
  if(!this.r)return new Q(this.a**BigInt(k),this.b**BigInt(k));
  let v=new Q(1n);for(let j=0;j<k;j++)v=v.mul(this);return v;
 }
 zero(){return this.a===0n&&this.r===0n}
 eq(t){return this.a===t.a&&this.b===t.b&&this.r===t.r}
 toString(){return this.r!==0n?"("+this.a+(this.r<0n?"":"+")+this.r+"√"+Q.radicand+")/"+this.b:this.b===1n?""+this.a:this.a+"/"+this.b;}
}
const q=(a,b=1)=>new Q(a,b), z=q(0), o=q(1), h=q(1,2);
const sum=ls=>ls.reduce((s,v)=>s.add(v),z);
const prod=ls=>ls.reduce((s,v)=>s.mul(v),o);
const dot=(a,b)=>sum(a.map((v,i)=>v.mul(b[i])));
const matv=(A,v)=>A.map(row=>dot(row,v));
const rowm=(r,A)=>A[0].map((_,j)=>dot(r,A.map(row=>row[j])));
const powers=(c,m)=>c.map(x=>x.pow(m));
const scaled=(a,r)=>r.map(x=>a.mul(x));
const plus=(a,b)=>a.map((v,j)=>v.add(b[j]));
const minus=(a,b)=>a.map((v,j)=>v.sub(b[j]));
function insist(f,where){if(!f)throw Error(where);}
function solve(rows, rhs){
 const n=rhs.length,M=rows.map((v,i)=>[...v,rhs[i]]);
 let det=o;
 for(let j=0;j<n;j++){
  let k=j;while(k<n&&M[k][j].zero())k++;
  if(k===n)throw Error("singular solve");
  if(k!==j){[M[k],M[j]]=[M[j],M[k]];det=z.sub(det);}
  const a=M[j][j];det=det.mul(a);
  M[j]=M[j].map(v=>v.div(a));
  for(let i=0;i<n;i++)if(i!==j)M[i]=minus(M[i],scaled(M[i][j],M[j]));
 }
 return [M.map(v=>v[n]),det];
}
// Enumerate by canonical sorted multisets of previously generated trees,
// rather than leaf grafting. Each code is parentheses around child codes.
const forest=[[],[{t:[],s:1,d:1n,key:"()"}]];
for(let n=2;n<=7;n++) {
 const pool=forest.slice(1).flat(), found=[];
 function add(k,left,a){if(!left){found.push({t:a,s:n,d:a.reduce((d,b)=>d*b.d,BigInt(n)),key:"("+a.map(b=>b.key).join("")+")"});return;}
  for(let j=k;j<pool.length;j++){const v=pool[j];if(v.s>left)break;add(j,left-v.s,[...a,v]);}}
 add(0,n-1,[]);forest.push(found);
}
insist(forest.slice(1).map(a=>a.length).join(",")==="1,1,2,4,9,20,48","trees");
function profile(A){
 const memo=new Map();
 function v(t){if(!memo.has(t.key)){
  const m=t.t.map(u=>matv(A,v(u)));
  memo.set(t.key,A.map((_,i)=>prod(m.map(c=>c[i]))));
 }return memo.get(t.key);}
 return v;
}
function checked(A,b,p,m){
 const V=profile(A);
 for (let n=1;n<=p;n++) for(const t of forest[n]) {
  const d=Array.from({length:m},(_,j)=>BigInt(n+j+1)).reduce((d,a)=>d*a,t.d);
  insist(dot(b,V(t)).eq(q(1,d)),"tree "+m+":"+t.key);
 }
 return V;
}
function lweight(xs,i){
 let p=[o];
 const s=xs[i];
 for(const t of xs.filter((v,j)=>j!==i)){
  const old=p;p=Array(old.length+1).fill(z);
  for(let j=0;j<old.length;j++){
   p[j]=p[j].sub(old[j].mul(t));p[j+1]=p[j+1].add(old[j]);
  }
 }
 return sum(p.map((a,j)=>a.div(q(j+1)))).div(prod(xs.filter((v,j)=>j!==i).map(t=>s.sub(t))));
}
function head(u,v){
 const A=Array.from({length:6},()=>Array(6).fill(z)),c=[z,q(2,3).mul(u),u,v,h,o], b=Array(6).fill(z);
 const I=[0,2,3,4,5];I.forEach((i,j)=>b[i]=lweight(I.map(i=>c[i]),j));
 A[1][0]=c[1];A[2][1]=q(3,4).mul(u);
 A[3][1]=q(3,4).mul(v.pow(2)).mul(q(3).mul(u).sub(q(2).mul(v))).div(u.pow(2));
 A[3][2]=v.pow(2).mul(v.sub(u)).div(u.pow(2));
 A[4][1]=z.sub(sum([2,3].map(i=>b[i].mul(A[i][1]).mul(o.sub(c[i]))))).div(b[4].mul(h));
 A[5][1]=z.sub(sum([2,3,4].map(i=>b[i].mul(A[i][1]).mul(c[i])))).div(b[5]);
 A[5][4]=b[4].mul(h).div(b[5]);
 for(let i=4;i<=5;i++){
  const s=c[i].pow(2).mul(h).sub(A[i][1].mul(c[1])).sub(A[i][4].mul(c[4]));
  const t=c[i].pow(3).div(q(3)).sub(A[i][1].mul(c[1].pow(2))).sub(A[i][4].mul(c[4].pow(2)));
  A[i][3]=t.sub(u.mul(s)).div(v.mul(v.sub(u))); A[i][2]=s.sub(v.mul(A[i][3])).div(u);
 }
 for(let i=2;i<=5;i++)A[i][0]=c[i].sub(sum(A[i]));
 insist(A.every((r,i)=>sum(r).eq(c[i])&&r.slice(i).every(t=>t.zero())),"head clocks/strictness");
 return [A,b,c];
}
function test(str,cases){
 const [u,v,x,y]=cases.map(([a,b])=>q(a,b));
 const [H,b,c]=head(u,v),V=checked(H,b,5,0);
 const d=matv(H,c), g=minus(d,scaled(h,powers(c,2))),k=matv(H,g);
 const e=minus(matv(H,powers(c,2)),scaled(q(1,3),powers(c,3)));
 insist(!g[1].zero()&&g.every((a,i)=>i===1||a.zero())&&b[1].zero(),"single dirty support");
 insist(e.every((a,i)=>a.eq(g[i].mul(e[1].div(g[1])))),"one cubic defect");
 const basis=[Array(6).fill(o),c,powers(c,2),powers(c,3),g,k];
 const read=vs=>solve(basis,vs)[0];
 // Independently pressure-test model factorization, not just a rank number.
 for(let i=0;i<4;i++){
  const drow=read(basis.map((_,j)=>i===j?o:z));
  for(let n=1;n<=4;n++)for(const t of forest[n])
   insist(dot(drow,V(t)).eq(i===n-1?q(n,t.d):z),"head model factorization");
 }
 const L1=rowm(b,H), L2=read([q(1,6),q(1,24),q(1,60),q(1,120),z,z]);
 insist(L1.every((a,i)=>a.eq(b[i].mul(o.sub(c[i])))),"old adjoint");
 const R=minus(L2,rowm(L1,H)), K=read([z,z,z,z,z,o]), p4=powers(c,4), Ck=k.map((a,i)=>a.mul(c[i]));
 const aa=q(1,30).sub(dot(L1,p4)), bb=z.sub(dot(L1,Ck));
 function lift(X){
  const P=read([o,X,X.pow(2),X.pow(3),z,z]);
  const [rho,w]=solve([[X.pow(4).sub(dot(P,p4)),z.sub(dot(K,p4))],
                       [z.sub(dot(P,Ck)),X.sub(dot(K,Ck))]],[aa,bb])[0];
  insist(!rho.zero(),"nonzero beta weight");
  const S=plus(P,scaled(w.div(rho),K));
  const s=plus(rowm(S,H),scaled(o.div(rho),R));
  insist(sum(s).eq(X)&&dot(s,c).eq(X.pow(2).mul(h))&&S[1].zero(),"actual stage conditions");
  const L=minus(L1,scaled(rho,S)).concat(rho);
  const Vin=checked(H.concat([s]).map(v=>v.concat(z)),L,5,1);
  for(let n=1;n<=4;n++)for(const t of forest[n])
    insist(Vin(t)[6].eq(dot(S,V(t))),"actual low evaluation");
  return [rho,S,s,L];
 }
 const [rx,Sx,sx,Rx]=lift(x),[ry,Sy,sy]=lift(y);
 const b7=rx.div(y.sub(x)), b8=ry.div(x.sub(y)), a87=rx.div(b8);
 const af=H.map(a=>a.concat(z,z)).concat([sx.concat(z,z),minus(sy,scaled(a87,Sx)).concat(a87,z)]);
 const B=minus(minus(b,scaled(b7,Sx)),scaled(b8,Sy)).concat(b7,b8);
 insist(rowm(B,af).every((v,i)=>v.eq(Rx.concat(z)[i])),"exact backward row");
 insist(af.every((r,i)=>r.slice(i).every(v=>v.zero())),"full strictness");
 const W=checked(af,B,6,0),Bush=forest[7].find(t=>t.t.length===6);
 const residual=dot(B,W(Bush)).mul(q(7)).sub(o);
 return {head:str,u:u.toString(),v:v.toString(),x:x.toString(),y:y.toString(),
         oldBush6:aa.toString(),rhoX:rx.toString(),rhoY:ry.toString(),
         clearedBush7:residual.toString(), exactSix:!residual.zero()};
}

{

const a=q(1,3),d=q(2,3),x=q(1,4),y=q(7,10);
const aa=x.pow(2).mul(q(3).mul(d).sub(q(2).mul(x))).div(q(6).mul(a).mul(d.sub(a)));
const ab=x.pow(2).mul(q(2).mul(x).sub(q(3).mul(a))).div(q(6).mul(d).mul(d.sub(a)));
const c=[z,a,d,x,y,o];
const g2=z.sub(a.pow(2).mul(h)),g3=z.sub(aa.mul(g2).div(ab)),a32=g3.add(d.pow(2).mul(h)).div(a);
const g=[z,g2,g3,z,z,z];
const A=[[z,z,z,z,z,z],[a,z,z,z,z,z],[d.sub(a32),a32,z,z,z,z],[x.sub(aa).sub(ab),aa,ab,z,z,z]];
const b=[lweight([z,x,y,o],0),z,z,lweight([z,x,y,o],1),lweight([z,x,y,o],2),lweight([z,x,y,o],3)];
const F=[c.slice(0,4).map(_=>o),c.slice(0,4),powers(c,2).slice(0,4),g.slice(0,4)];
const rhs=t=>[t,t.pow(2).mul(h),t.pow(3).div(q(3)),z];
A.push(solve(F,rhs(y))[0].concat(z,z));
const a65=b[4].mul(o.sub(y)).div(b[5]), rt=minus(rhs(o),scaled(a65,[o,y,y.pow(2),z]));
A.push(solve(F,rt)[0].concat(a65,z));
const V=checked(A,b,5,0), L1=rowm(b,A);
insist(L1.every((v,i)=>v.eq(b[i].mul(o.sub(c[i])))),"old reverse identity");
insist(minus(matv(A,c),scaled(h,powers(c,2))).every((v,i)=>v.eq(g[i])),"literal defects");
const Cp=g.map((u,i)=>u.mul(c[i])), k=matv(A,g), Hg=minus(matv(A,powers(c,2)),scaled(q(1,3),powers(c,3)));
insist([k,Hg].every(v=>[0,3,4,5].every(j=>v[j].zero())),"actual regular rows");
const E=[c.map(_=>o),c,powers(c,2),powers(c,3),g,Cp];
const read=vals=>solve(E,vals)[0];
const det=solve(E,E.map(_=>z))[1];
const L2=read([q(1,6),q(1,24),q(1,60),q(1,120),z,z]), difference=minus(L2,rowm(L1,A));
const af=q(1,2), bf=q(4,5);
function lift(X){
 const sigma=read([o,X,X.pow(2),X.pow(3),z,z]);
 const rho=dot(b,powers(c,5)).sub(q(1,6)).div(prod([z,x,y,o].map(t=>X.sub(t))));
 const s=plus(rowm(sigma,A),scaled(o.div(rho),difference));
 const L=minus(L1,scaled(rho,sigma)).concat(rho);
 checked(A.concat([s]).map(v=>v.concat(z)),L,5,1);
 return [s,sigma,rho,L];
}
const [sx,Sx,rx,Rx]=lift(af),[sy,Sy,ry,Ry]=lift(bf);
const b7=rx.div(bf.sub(af)),b8=ry.div(af.sub(bf)),a87=rx.div(b8);
const B=minus(minus(b,scaled(b7,Sx)),scaled(b8,Sy)).concat(b7,b8);
const A8=A.map(v=>v.concat(z,z)).concat([sx.concat(z,z),minus(sy,scaled(a87,Sx)).concat(a87,z)]);
const W=checked(A8,B,6,0),U=forest[7].find(t=>t.t.length===6);
const defect7=dot(B,W(U)).mul(q(7)).sub(o);
const TT=v=>v.concat(dot(Sx,v),dot(Sy,v));
const Gram=[g,Cp].map(v=>[g,Cp].map(w=>dot(B,TT(v).map((r,i)=>r.mul(TT(w)[i])))));

insist(det.eq(q(7,64000)),"two-dirty full E3 rank");
insist(rx.eq(q(1,30))&&ry.eq(q(-25,528)),"two-dirty Beta weights");
insist(defect7.eq(q(59,24000)),"two-dirty exact ordinary order 6");
insist(Gram.every(row=>row.every(t=>t.zero())),"two-dirty rank zero");
insist(B[1].zero()&&B[2].zero()&&Sx[1].zero()&&Sx[2].zero()&&Sy[1].zero()&&Sy[2].zero(),"actual dirty coordinate reads");
text("Independent Cg: 17+17 Beta lifts, all 37 ordinary conditions, Gram rank zero, cleared bush-seven 59/24000.");

}
{

const [H,b,c]=head(q(1,3),q(19,24));checked(H,b,5,0);
const g=minus(matv(H,c),scaled(h,powers(c,2))), k=matv(H,g);
const e=minus(matv(H,powers(c,2)),scaled(q(1,3),powers(c,3)));
const E=[c.map(_=>o),c,powers(c,2),powers(c,3),g,k], read=vals=>solve(E,vals)[0];
const L1=rowm(b,H), L2=read([q(1,6),q(1,24),q(1,60),q(1,120),z,z]);
const Q2=minus(L2,rowm(L1,H));
const tail=read([z,z,z,z,z,o]),Ck=k.map((u,i)=>u.mul(c[i])),
 C4=powers(c,4),d0=dot(tail,Ck),c0=dot(tail,C4),a0=q(1,30).sub(dot(L1,C4)),b0=z.sub(dot(L1,Ck));
const y=c[1],x=q(3,5);
insist(a0.mul(y.sub(d0)).add(c0.mul(b0)).zero(),"dirty-clock compatibility");
insist(!a0.zero()&&!c0.zero(),"actual nontrivial dirty branch");
function L(t,bad){
 const lam=read([o,t,t.pow(2),t.pow(3),z,z]);
 const rr=bad?[o,z.sub(a0.div(c0))]:solve([[t.pow(4).sub(dot(lam,C4)),z.sub(c0)],[z.sub(dot(lam,Ck)),t.sub(d0)]],[a0,b0])[0];
 const [rho,w]=rr, j=w.div(rho);
 const S=read([o,t,t.pow(2),t.pow(3),bad?g[1]:z,j]);
 const s=plus(rowm(S,H),scaled(o.div(rho),Q2)), R=minus(L1,scaled(rho,S)).concat(rho);
 const V=checked(H.concat([s]).map(r=>r.concat(z)),R,5,1);
 insist(sum(s).eq(t),"lift clock");
 for(let n=1;n<=4;n++)for(const u of forest[n])insist(V(u)[6].eq(dot(S,profile(H)(u))),"factor");
 return [S,s,rho,j];
}
const [Sx,sx,rx,jx]=L(x,false),[Sy,sy,ry,jy]=L(y,true);
const b7=rx.div(y.sub(x)),b8=ry.div(x.sub(y)),a87=rx.div(b8);
const A=H.map(r=>r.concat(z,z)).concat([sx.concat(z,z),minus(sy,scaled(a87,Sx)).concat(a87,z)]);
const B=minus(minus(b,scaled(b7,Sx)),scaled(b8,Sy)).concat(b7,b8);
const V=checked(A,B,5,0), fails=[];
for(const t of forest[6]){const e=dot(B,V(t)).sub(q(1,t.d));if(!e.zero())fails.push([t.key,e.toString()]);}
const T=w=>w.concat(dot(Sx,w),dot(Sy,w));
const Gram=[g,k].map(u=>[g,k].map(v=>dot(B,T(u).map((x,i)=>x.mul(T(v)[i])))));

insist(rx.eq(q(-2125,6624))&&ry.eq(o)&&jx.eq(q(231,850))&&jy.eq(q(1,56)),"proportional lift controls");
insist(Gram[0][0].zero()&&Gram[0][1].eq(q(-5,4284))&&Gram[1][1].eq(q(-65969,27528984)),"proportional rank two");
insist(fails.length===1&&fails[0][0]==="((())((())))"&&fails[0][1]==="-5/4284","sole failing rooted fork");
text("Proportional Cg: 17+17 Beta lifts, Gram rank two; sole order-six failure is the tall (2,3) fork, -5/4284.");

}

{

const a=q(1,3),x=q(1,4),y=q(7,10),a32=q(1,12),c=[z,a,a,x,y,o];
const R=t=>q(5,6).mul(t.pow(3)).sub(t.pow(2)).add(q(1,4).mul(t));
const K=t=>q(-3,5).mul(R(t));
const g2=z.sub(a.pow(2).mul(h)),g3=a.mul(a32).sub(a.pow(2).mul(h)),g=[z,g2,g3,z,z,z];
const b=[lweight([z,x,y,o],0),z,z,lweight([z,x,y,o],1),lweight([z,x,y,o],2),lweight([z,x,y,o],3)];
const F3=[c.slice(0,3).map(_=>o),c.slice(0,3),g.slice(0,3)];
const A=[[z,z,z,z,z,z],[a,z,z,z,z,z],[a.sub(a32),a32,z,z,z,z],
         solve(F3,[x,x.pow(2).mul(h),K(x)])[0].concat(z,z,z)];
const F4=[c.slice(0,4).map(_=>o),c.slice(0,4),powers(c,2).slice(0,4),g.slice(0,4)];
const rhs=t=>[t,t.pow(2).mul(h),t.pow(3).div(q(3)).sub(q(2,3).mul(K(t))),K(t)];
A.push(solve(F4,rhs(y))[0].concat(z,z));
const a65=b[4].mul(o.sub(y)).div(b[5]), rt=minus(rhs(o),scaled(a65,[o,y,y.pow(2),z]));
A.push(solve(F4,rt)[0].concat(a65,z));
const V=checked(A,b,5,0), L1=rowm(b,A);
insist(L1.every((v,i)=>v.eq(b[i].mul(o.sub(c[i])))),"literal old adjoint");
insist(minus(matv(A,c),scaled(h,powers(c,2))).every((v,i)=>v.eq(g[i])),"literal dirty support");
const k=matv(A,g), hd=minus(matv(A,powers(c,2)),scaled(q(1,3),powers(c,3)));
insist(hd.every((v,i)=>v.eq(q(2,3).mul(a.mul(g[i]).sub(k[i])))),"literal h relation");
insist([0,3,4,5].every(i=>k[i].eq(K(c[i]))),"regular-clock K interpolation");
const E=[c.map(_=>o),c,powers(c,2),powers(c,3),g,k];
const det=solve(E,E.map(_=>z))[1];
for(let i=0;i<4;i++){
 const L=solve(E,E.map((_,j)=>i===j?o:z))[0];
 for(let n=1;n<=4;n++)for(const t of forest[n])
   insist(dot(L,V(t)).eq(i===n-1?q(n,t.d):z),"literal no model alias");
}
insist(!g2.zero()&&!g3.zero()&&!g2.eq(g3),"independent dirty g and g squared");
const a0=q(1,30).sub(dot(L1,powers(c,4))), b0=z.sub(dot(L1,c.map((v,i)=>v.mul(k[i]))));
insist(b0.sub(q(-1,2).mul(a0)).eq(q(-1,1200)),"impossible honest Beta lift");
function liftRow(M,p,t){
 const W=profile(M), cols=[], data=[];
 for(let n=1;n<=p;n++)for(const u of forest[n]){cols.push(W(u));data.push(t.pow(n).div(q(u.d)));}
 const sel=[], n=M.length, F=cols.map((r,i)=>[...r,data[i]]);
 let j=0;
 for(let i=0;i<n;i++){
  let k=j;while(k<F.length&&F[k][i].zero())k++;
  insist(k<F.length,"complete literal moment rank");
  [F[j],F[k]]=[F[k],F[j]];
  F[j]=scaled(o.div(F[j][i]),F[j]);
  for(let l=0;l<F.length;l++)if(l!==j)F[l]=minus(F[l],scaled(F[l][i],F[j]));
  j++;
 }
 const s=F.slice(0,n).map(r=>r[n]);insist(cols.every((v,i)=>dot(s,v).eq(data[i])),"literal decoder moments");
 return s;
}
const r1=[o,q(1,3),q(2,3)].map(t=>liftRow(A,4,t));
const A9=A.concat(r1).map(v=>v.concat(z,z,z));
const r2=[q(1,4),h,q(3,4)].map(t=>liftRow(A9,5,t));
const A12=A9.concat(r2).map(v=>v.concat(z,z,z));
const b12=[q(7,90),z,z,z,z,z,q(7,90),z,z,q(32,90),q(12,90),q(32,90)];
const U=checked(A12,b12,6,0),t7=forest[7].find(t=>t.t.length===6);
insist(dot(b12,U(t7)).mul(q(7)).sub(o).eq(q(1,384)),"wider two-layer exact order");

insist(det.eq(q(7,1920000)),"counterexample full E3");
insist(L1.every((w,i)=>w.eq(b[i].mul(o.sub(c[i])))),"counterexample old adjoint recheck");
insist(a0.eq(q(1,2400))&&b0.eq(q(-1,960)),"counterexample exact incompatible Beta targets");
insist(A12.every((r,i)=>r.slice(i).every(v=>v.zero())),"counterexample wider literal strictness");
insist(A12.slice(6,9).every(r=>r.slice(6).every(v=>v.zero()))
    && A12.slice(9).every(r=>r.slice(9).every(v=>v.zero())),"counterexample wider square-zero suffix");
text("No two physical rows: E3/model joint rank 6, incompatible honest Beta targets 1/2400 and -1/960; actual 12-stage two-layer continuation passes all 37 and bush-seven fails by 1/384 cleared.");


 // Enforce the adjoint in the final row, rather than requiring every
 // output-supported row to be truthful through size six.
 function endpointReplay(nodes,weights,clearedBush){
  const end=A.length+nodes.length-2, n=end+1;
  const zeros=k=>Array(k).fill(z);
  const B=[weights[0],...zeros(A.length-1),...weights.slice(1)];
  const M=A.map(r=>r.concat(zeros(n-r.length)));
  for(const x of nodes.slice(1,-1))M.push(liftRow(A,4,x).concat(zeros(n-A.length)));
  const clocks=M.map(sum).concat(o);
  let last=B.map((w,i)=>w.mul(o.sub(clocks[i])));
  for(let i=0;i<end;i++)if(!B[i].zero())last=minus(last,scaled(B[i],M[i]));
  M.push(scaled(o.div(B[end]),last));
  insist(M.every((r,i)=>r.length===n&&sum(r).eq(clocks[i])&&r.slice(i).every(v=>v.zero())),
      "endpoint strictness and clock");
  insist(M.slice(A.length,end).every(r=>r.slice(A.length).every(v=>v.zero())),
      "only endpoint feeds from suffix");
  insist(rowm(B,M).every((v,i)=>v.eq(B[i].mul(o.sub(clocks[i])))),"forced adjoint");
  const V=checked(M,B,6,0);
  for(const ts of forest.slice(1,6))for(const u of ts){
   const row=V(u);
   for(let i=0;i<n;i++)if(!B[i].zero())
    insist(row[i].eq(q(u.s,u.d).mul(clocks[i].pow(u.s-1))),"truthful through size five");
  }
  insist(dot(B,V(t7)).mul(q(7)).sub(o).eq(clearedBush),"endpoint exact order six");
  text({stages:n,checked:37,clearedBush7:clearedBush.toString()});
 }
 endpointReplay([z,new Q(5,10,-1),new Q(5,10,1),o],[q(1,12),q(5,12),q(5,12),q(1,12)],q(1,300));
 endpointReplay([z,q(1,5),h,q(4,5),o],[q(1,16),q(125,432),q(8,27),q(125,432),q(1,16)],q(1,1000));

 // Keep two regular head stages in the quadrature; their order-four
 // defects are cancelled by the pair of new donor rows.
 {
 const s=q(1,3), t=q(2,3), nodes=[z,x,y,s,t,o], ix=[0,3,4,6,7,8];
 const B=Array(9).fill(z);ix.forEach((i,j)=>B[i]=lweight(nodes,j));
 insist([B[6],B[7],B[8]].every(w=>!w.zero()),"three active new rows");
 const W=[B[6].mul(o.sub(s)),B[7].mul(o.sub(t))];
 const old=B.slice(0,6).map((w,i)=>w.mul(o.sub(c[i])));
 const [k1,k2]=solve([W,[W[0].mul(s),W[1].mul(t)]],
      [z.sub(dot(old,k)),z.sub(dot(old,c.map((v,i)=>v.mul(k[i]))))])[0];
 const F=minus(matv(A,powers(c,3)),scaled(q(1,4),powers(c,4))), U=matv(A,k);
 const f1=z.sub(dot(old,F)).div(W[0]), u1=z.sub(dot(old,U)).div(W[0]);
 const donor=(X,kX,Fx,Ux)=>solve(E,[X,X.pow(2).mul(h),X.pow(3).div(q(3)).sub(q(2,3).mul(kX)),
   X.pow(4).div(q(4)).add(Fx),kX,Ux])[0].concat(z,z,z);
 const M=A.map(r=>r.concat(z,z,z)).concat([donor(s,k1,f1,u1),donor(t,k2,z,z)]);
 const cc=c.concat(s,t,o);
 let last=B.map((v,i)=>v.mul(o.sub(cc[i])));
 for(let i=0;i<M.length;i++)last=minus(last,scaled(B[i],M[i]));
 M.push(scaled(o.div(B[8]),last));
 insist(M.every((r,i)=>sum(r).eq(cc[i])&&r.slice(i).every(v=>v.zero())),"three new rows strict and clocks");
 insist(rowm(B,M).every((v,i)=>v.eq(B[i].mul(o.sub(cc[i])))),"new exact adjoint");
 const gg=minus(matv(M,cc),scaled(h,powers(cc,2))), KK=matv(M,gg);
 insist(gg.every((v,i)=>B[i].zero()||v.zero()),"stage order two on the output support");
 insist([0,1,2].every(d=>dot(B,KK.map((v,i)=>v.mul(cc[i].pow(d)))).zero()),"balanced cubic defect");
 const hh=minus(matv(M,powers(cc,2)),scaled(q(1,3),powers(cc,3)));
 insist(hh.every((v,i)=>v.eq(q(2,9).mul(gg[i]).sub(q(2,3).mul(KK[i])))),"extended cubic relation");
 const V9=checked(M,B,6,0), unpaid=dot(B,V9(t7)).mul(q(7)).sub(o);
 insist(unpaid.eq(q(1,300)),"rational nine-stage exact order six");
 text({stages:9,clocks:cc.map(String),weights:B.map(String),K:[k1,k2].map(String),F:f1.toString(),U:u1.toString(),
  append:M.slice(6).map(row=>row.map(String)),clearedBush7:unpaid.toString()});
 }
}

{
 // Exact controls for the criterion with stage order two on the output support.
 const rationalList=r=>r?r.split(" ").map(v=>q(...v.split("/").map(BigInt))):[];
 function retainedControl(rows,weights,wantG,wantDet){
  const H=["",...rows].map(rationalList).map(r=>r.concat(Array(6-r.length).fill(z)));
  const b=rationalList(weights),c=H.map(sum),g=minus(matv(H,c),scaled(h,powers(c,2)));
  const w=g.map((v,i)=>v.mul(c[i])), W=[Array(6).fill(o),c,powers(c,2),powers(c,3),g,w];
  const V=checked(H,b,5,0);
  insist(g.every((v,i)=>v.eq(rationalList(wantG)[i])),"old numerical stage-order defects");
  insist(solve(W,W.map(_=>z))[1].eq(rationalList(wantDet)[0]),"old six-column determinant");
  for(let j=0;j<4;j++){
   const D=solve(W,W.map((_,i)=>i===j?o:z))[0];
   for(let n=1;n<=4;n++)for(const t of forest[n])
    insist(dot(D,V(t)).eq(n-1===j?q(n,t.d):z),"old polynomial decoder");
  }
  return [H,b,c,g,w,W,V];
 }
 const [H0,b0,c0,g0,w0,W0,V0]=retainedControl(
  ["1/4","1 -1/2","133/48 -121/42 121/336","-1/16 415/968 11/16 -147/484",
   "-5/21 3046/2541 -44/21 120/121 8/7"],
  "7/90 48/121 2/15 -224/5445 16/45 7/90",
  "0 -1/32 -1/4 -4/7 3/32 -1/7","-27225/25690112");
 const tall6=forest[6].find(t=>t.key==="(((((())))))");
 insist(dot(b0,V0(tall6)).mul(q(720)).sub(o).eq(q(-1,8)),"no-clean exact order five");
 insist(c0.every((v,i)=>v.zero()||!g0[i].zero()),"no nonzero clean clock");

 {
 // The same no-clean head has an eight-stage algebraic continuation and
 // a nine-stage rational continuation with genuine signed cancellation.
 const a=q(1,4),x=h,y=q(3,4),e0=Array(6).fill(o), C2g=w0.map((v,i)=>v.mul(c0[i])), g2=g0.map(v=>v.pow(2));
 const h0=t=>q(1,6).add(h.mul(t.sub(a))), k0=t=>q(-1,4).mul(t.sub(a));
 const cc=c0.concat(x,y,o), G0=g0.concat(q(8,21),q(4,21),z);
 const B=[q(7,90),z,z,z,z,z,z,z,z];
 for(const [i,j,w] of [[1,3,q(16,45)],[2,6,q(2,15)],[4,7,q(16,45)],[5,8,q(7,90)]])
  [B[i],B[j]]=solve([[o,o],[G0[i],G0[j]]],[w,z])[0];
 insist([B[6],B[7],B[8]].every(v=>!v.zero()),"all three new weights nonzero");
 const sums=[a,x,y,o].map(t=>dot(B,cc.map((v,i)=>v.eq(t)?G0[i].pow(2):z)));
 insist(sums.every((s,i)=>s.eq(rationalList("-2/315 4/315 -2/315 0")[i])),"genuine signed defect cancellation");
 const oldMark=B.slice(0,6).map((v,i)=>v.mul(o.sub(c0[i]))), scale=B[6].mul(o.sub(x));
 const F=minus(matv(H0,powers(c0,3)),scaled(q(1,4),powers(c0,4)));
 const f7=z.sub(dot(oldMark,F)).div(scale), u7=z.sub(dot(oldMark,matv(H0,w0))).div(scale);
 const donor=(t,g,f,u)=>solve(W0,[t,t.pow(2).mul(h).add(g),t.pow(3).div(q(3)).add(h0(t).mul(g)),
                                 t.pow(4).div(q(4)).add(f),k0(t).mul(g),u])[0].concat(z,z,z);
 const A=H0.map(r=>r.concat(z,z,z)).concat([donor(x,G0[6],f7,u7),donor(y,G0[7],z,z)]);
 let end=B.map((v,i)=>v.mul(o.sub(cc[i])));
 for(let i=0;i<A.length;i++)end=minus(end,scaled(B[i],A[i]));
 A.push(scaled(o.div(B[8]),end));
 const G9=minus(matv(A,cc),scaled(h,powers(cc,2))),V9=checked(A,B,6,0);
 const bush7=forest[7].find(t=>t.t.length===6);
 insist(A.every((r,i)=>r.slice(i).every(v=>v.zero())&&sum(r).eq(cc[i])),"signed explicit clocks");
 insist(G9.every((v,i)=>v.eq(G0[i]))&&dot(B,V9(bush7)).mul(q(7)).sub(o).eq(q(1,384)),"literal signed nine, exact order six");

 // The only possible first-Beta clocks obey one rational quadratic.
 const poly=(P,t)=>P.reduceRight((v,a)=>v.mul(t).add(a),z), C4=powers(c0,4);
 const p3=t=>poly([z,q(31,200),q(-51,50),q(37,20)],t), G=t=>poly([z,q(-31,7),q(80,7),q(-50,7)],t);
 insist(C4.every((v,i)=>v.eq(p3(c0[i]).sub(q(7,50).mul(c0[i].sub(a)).mul(g0[i])))),"zero bush discrepancy gives cubic g");
 const L1=rowm(b0,H0), tC=z.sub(dot(L1,C2g)),tg=z.sub(dot(L1,g2));
 insist(tC.eq(q(-1,960))&&tg.eq(q(13,2688)),"two exact shifted targets");
 const sigma=(t,g)=>solve(W0,[o,t,t.pow(2),t.pow(3),g,t.mul(g)])[0];
 const N=t=>prod([z,x,y,o].map(u=>t.sub(u)));
 for(let j=0;j<=6;j++){ // polynomial degrees at most 5 and 6
  const t=q(j),g=G(t),S=sigma(t,g), l=q(25,14).sub(q(50,7).mul(t));
  const r=q(2015,196).add(t.mul(q(-2375,49).add(t.mul(q(2500,49)))));
  insist(t.pow(2).mul(g).sub(dot(S,C2g)).eq(N(t).mul(l))
     &&g.pow(2).sub(dot(S,g2)).eq(N(t).mul(r)),"exact discrepancy polynomial identities");
  insist(tC.mul(r).sub(tg.mul(l)).mul(q(4704)).eq(q(-91).add(t.mul(q(400).sub(t.mul(q(250)))))),"forced quadratic");
 }
 const L2=solve(W0,rationalList("1/6 1/24 1/60 1/120 0 0"))[0], rem=minus(L2,rowm(L1,H0));
 const virtual=t=>{
  const g=G(t),S=sigma(t,g),D=t.pow(2).mul(g).sub(dot(S,C2g)),rho=tC.div(D);
  const s=plus(rowm(S,H0),scaled(o.div(rho),rem));
  checked(H0.concat([s]).map(r=>r.concat(z)),minus(L1,scaled(rho,S)).concat(rho),5,1);
  return [s,S,rho];
 };
 insist([...W0.flat(),...b0,...rem,tC].every(v=>v.r===0n),"only rational coefficients enter the new field");
 Q.radicand=690n;
 try{
  const p=new Q(40,50,-1),qv=new Q(40,50,1);
  insist([p,qv].every(t=>poly([q(91),q(-400),q(250)],t).zero()),"two exact quadratic roots");
  const [s0,S0,p0]=virtual(p),[s1,S1,p1]=virtual(qv), b7=p0.div(qv.sub(p)), b8=p1.div(p.sub(qv)), tap=p0.div(b8);
  const M=H0.map(r=>r.concat(z,z)).concat([s0.concat(z,z),minus(s1,scaled(tap,S0)).concat(tap,z)]);
  insist(M.every((r,i)=>r.slice(i).every(v=>v.zero())&&sum(r).eq(c0.concat(p,qv)[i])),"algebraic explicit clocks");
  const beta=minus(minus(b0,scaled(b7,S0)),scaled(b8,S1)).concat(b7,b8), V8=checked(M,beta,6,0);
  insist(dot(beta,V8(bush7)).mul(q(7)).sub(o).eq(q(19,12000)),"literal algebraic eight, exact order six");
 } finally{Q.radicand=5n;}
 text("Same no-clean head: signed rational nine and algebraic eight; exact rooted orders, quadratic clock obstruction over Q.");
 }
 const [H,b,c,g,w,W]=retainedControl(
  ["1/4","49/25 -63/50","131/336 -4/27 25/3024","481/38400 3512767/864000 11713/69120 -56763/16000",
   "4/21 -1816/135 -129295/170289 68/5 1280/901"],
  "1/14 64/81 1250/510867 -32/81 32000/72981 5/54",
  "0 -1/32 -14/25 -1/16 1/320 0","-4597803/32768000000");
 insist(c.every((v,i)=>v.zero()||v.eq(o)||!g[i].zero())&&g[5].zero(),"only the old endpoint is clean besides zero");
 const u=q(1,5), v=h, end=q(4,5), cc=c.concat(u,v,end), B=rationalList("1/16 0 0 0 0 1/16 125/432 8/27 125/432");
 const bw=B.slice(0,6).map((a,i)=>a.mul(end.sub(c[i]))), alpha=B[6].mul(end.sub(u));
 const ff=minus(matv(H,powers(c,3)),scaled(q(1,4),powers(c,4)));
 const f7=z.sub(dot(bw,ff)).div(alpha), Aw7=z.sub(dot(bw,matv(H,w))).div(alpha);
 const donor=(X,F,U)=>solve(W,[X,X.pow(2).mul(h),X.pow(3).div(q(3)),X.pow(4).div(q(4)).add(F),z,U])[0].concat(z,z,z);
 const A=H.map(r=>r.concat(z,z,z)).concat([donor(u,f7,Aw7),donor(v,z,z)]);
 const adj=plus(B.map((a,i)=>a.mul(end.sub(cc[i]))),scaled(o.sub(end),b.concat(z,z,z)));
 let r=adj;for(let i=0;i<A.length;i++)r=minus(r,scaled(B[i],A[i]));
 A.push(scaled(o.div(B[8]),r));
 insist(A.every((r,i)=>sum(r).eq(cc[i])&&r.slice(i).every(v=>v.zero())),"retained endpoint explicit clocks");
 insist(rowm(B,A).every((v,i)=>v.eq(adj[i])),"last-clock adjoint");
 const V=checked(A,B,6,0),GG=minus(matv(A,cc),scaled(h,powers(cc,2)));
 insist(GG.every((d,i)=>B[i].zero()||d.zero()),"stage order two on output support");
 const bush7=forest[7].find(t=>t.t.length===6);
 insist(dot(B,V(bush7)).mul(q(7)).sub(o).eq(q(1,1000)),"retained-endpoint exact order six");
 text("Clean-node criterion controls: exact five with no clean nonzero clock; exact six in nine rational stages retaining old clock 1.");
}

{
 // One negative-discriminant fixed head. This block uses the existing
 // rooted evaluator and exact quadratic arithmetic, without a new generator.
 const L=r=>r?r.split(" ").map(v=>q(...v.split("/").map(BigInt))):[];
 const H=["","1/3","3/4 -1/4","3673/486 -17555/1782 7022/2673",
          "106/243 35216/284391 32/243 -88/3511","-31/66 212771/77242 -130/33 702/3511 27/11"]
  .map(L).map(r=>r.concat(Array(6-r.length).fill(z)));
 const b=L("11/120 4725/7022 -8/15 297/140440 27/40 11/120"), c=H.map(sum), a=q(1,3),x=h,y=q(2,3);
 const g=minus(matv(H,c),scaled(h,powers(c,2))),w=g.map((v,i)=>v.mul(c[i])),E=[Array(6).fill(o),c,powers(c,2),powers(c,3),g,w];
 const V=checked(H,b,5,0),t6=forest[6].find(t=>t.key==="(((((())))))");
 insist(dot(b,V(t6)).mul(q(720)).sub(o).eq(q(-1,9)),"negative control exactly order five");
 insist(solve(E,E.map(_=>z))[1].eq(q(-87775,514434888)),"negative control full E3");
 for(let k=0;k<4;k++) {
  const read=solve(E,E.map((_,j)=>j===k?o:z))[0];
  for(let d=1;d<=4;d++)for(const t of forest[d])
   insist(dot(read,V(t)).eq(d-1===k?q(d,t.d):z),"negative control model factorization");
 }
 insist(dot(b,powers(c,5)).eq(q(1,6)),"degree-five quadrature");
 const C2g=w.map((r,i)=>r.mul(c[i])),g2=g.map(r=>r.pow(2));
 const pol=(P,t)=>P.reduceRight((v,a)=>v.mul(t).add(a),z);
 const Bp=L("0 5/11 -70/33 250/99 -25/33"),G=L("0 -15/11 25/11 -25/33"),R=L("510725/19602 -14375/6534 625/1089");
 insist(w.every((v,i)=>v.sub(a.mul(g[i])).eq(pol(Bp,c[i]))),"head Cg polynomial plus repeated-clock defect");
 const L1=rowm(b,H),r1=z.sub(dot(L1,C2g)),r2=z.sub(dot(L1,g2)),r0=q(1,30).sub(dot(L1,powers(c,4)));
 insist(r0.zero()&&r1.eq(q(1,648))&&r2.eq(q(125,128304)),"exact three shifted targets");
 const nodal=t=>prod([z,x,y,o].map(v=>t.sub(v))), sig=(t,g)=>solve(E,[o,t,t.pow(2),t.pow(3),g,t.mul(g)])[0];
 for(let j=0;j<=6;j++){ // discrepancies have degree at most 5 and 6
  const t=q(j),v=pol(G,t),S=sig(t,v),N=nodal(t),D1=Bp[4].mul(t.sub(a)),D2=pol(R,t);
  insist(t.pow(2).mul(v).sub(dot(S,C2g)).eq(N.mul(D1))&&
      v.pow(2).sub(dot(S,g2)).eq(N.mul(D2)),"exact negative-control discrepancy identities");
  insist(r1.mul(D2).sub(r2.mul(D1)).eq(q(25,705672).mul(pol(L("1128 -75 25"),t))),"negative quadratic");
 }
 const L2=solve(E,L("1/6 1/24 1/60 1/120 0 0"))[0],def=minus(L2,rowm(L1,H)),bush7=forest[7].find(t=>t.t.length===6);
 Q.radicand=-4287n;
 try{
  const l=new Q(15,10,-1),r=new Q(15,10,1);
  const virt=t=>{
   const v=pol(G,t),S=sig(t,v),rho=r1.div(nodal(t).mul(Bp[4]).mul(t.sub(a)));
   const s=plus(rowm(S,H),scaled(o.div(rho),def));
   checked(H.concat([s]).map(r=>r.concat(z)),minus(L1,scaled(rho,S)).concat(rho),5,1);
   return [s,S,rho];
  };
  const [s0,S0,q0]=virt(l),[s1,S1,q1]=virt(r),b7=q0.div(r.sub(l)),b8=q1.div(l.sub(r)),u=q0.div(b8);
  const A=H.map(r=>r.concat(z,z)).concat([s0.concat(z,z),minus(s1,scaled(u,S0)).concat(u,z)]);
  const B=minus(minus(b,scaled(b7,S0)),scaled(b8,S1)).concat(b7,b8),T=checked(A,B,6,0);
  insist(dot(B,T(bush7)).mul(q(7)).sub(o).eq(q(17,900)),"imaginary-field eight, exact order six");
 } finally {Q.radicand=5n;}
 const B=L("11/120 9747/14044 -1444/2295 -2673/140440 87723/112360 0 44/459 -297/2809 11/120"),
       cc=c.concat(x,y,o), gg=g.concat(q(-361,264),q(-361,396),z);
 const donor=(t,v,F,U)=>solve(E,[t,t.pow(2).mul(h).add(v),t.pow(3).div(q(3)).add(q(2,3).mul(t).mul(v)),
   t.pow(4).div(q(4)).add(F),q(-2,5).mul(t.sub(a)).mul(v),U])[0].concat(z,z,z);
 const A=H.map(r=>r.concat(z,z,z)).concat([donor(x,gg[6],q(3972161,266967360),q(68029,53393472)),donor(y,gg[7],z,z)]);
 let end=B.map((r,i)=>r.mul(o.sub(cc[i])));for(let i=0;i<A.length;i++)end=minus(end,scaled(B[i],A[i]));
 A.push(scaled(o.div(B[8]),end));
 const T=checked(A,B,6,0);
 insist(dot(B,T(bush7)).mul(q(7)).sub(o).eq(q(1,216)),"negative-control rational nine, exact order six");
 text("Negative quadratic: no real eight; exact eight over Q(sqrt(-4287)) and exact rational nine.");
}
