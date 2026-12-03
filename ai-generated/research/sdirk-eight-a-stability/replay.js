const S=10n**65n;
const I=n=>{const u=BigInt(n)*S;return [u,u];};
const ZERO=I(0), ONE=I(1);
const add=(...xs)=>xs.reduce(([a,b],[c,d])=>[a+c,b+d],ZERO);
const neg=([a,b])=>[-b,-a], sub=(a,b)=>add(a,neg(b));
function floorDiv(a,b){const q=a/b,r=a%b;return r!==0n&&(r>0n)!==(b>0n)?q-1n:q;}
const ceilDiv=(a,b)=>-floorDiv(-a,b);
const min=xs=>xs.reduce((a,b)=>a<b?a:b), max=xs=>xs.reduce((a,b)=>a>b?a:b);
function mul2([a,b],[c,d]){
 const xs=[a*c,a*d,b*c,b*d];return [floorDiv(min(xs),S),ceilDiv(max(xs),S)];
}
const mul=(...xs)=>xs.reduce(mul2,ONE);
function div([a,b],[c,d]){
 if(c<=0n&&d>=0n)throw Error("division interval contains zero");
 const pairs=[[a*S,c],[a*S,d],[b*S,c],[b*S,d]];
 return [min(pairs.map(([u,v])=>floorDiv(u,v))),max(pairs.map(([u,v])=>ceilDiv(u,v)))];
}
const pow=(a,n)=>Array(n).fill(a).reduce(mul2,ONE);
function isqrt(n){
 if(n<2n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function sqrt([a,b]){if(a<0n)throw Error("negative radicand interval");return [isqrt(a*S),isqrt(b*S)+1n];}
const positive=([a])=>a>0n, negative=([,b])=>b<0n;
const inside=(x,a,b)=>x[0]>a[1]&&x[1]<b[0];
const bounds=(x,n=1000000n)=>[floorDiv(x[0]*n,S).toString(),ceilDiv(x[1]*n,S).toString()];
const frac=(p,q)=>div(I(p),I(q));
const dot=(a,b)=>add(...a.map((v,i)=>mul(v,b[i])));
const scale=(k,a)=>a.map(v=>mul(k,v));
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]??ZERO,b[i]??ZERO));
const minus=(a,b)=>plus(a,b.map(neg));
const pad=(n,a)=>[...Array(n).fill(ZERO),...a];
const prod=(a,b)=>a.reduce((v,c,i)=>plus(v,pad(i,scale(c,b))),[]);
const nodal=zs=>zs.reduce((q,z)=>prod(q,[neg(z),ONE]),[ONE]);
const value=(q,x)=>q.reduceRight((v,c)=>add(mul(x,v),c),ZERO);
const J=q=>[ZERO,...q.map((c,i)=>div(c,I(i+1)))];
const at=(q,x)=>scale(div(ONE,value(q,x)),q);
const lagrange=(xs,i)=>at(nodal(xs.filter((_,j)=>j!==i)),xs[i]);
const apply=(A,v)=>A.map(row=>dot(row,v));
function matrix(n,action){
 const cols=Array.from({length:n},(_,j)=>action(Array.from({length:n},(_,i)=>i===j?ONE:ZERO)));
 return cols[0].map((_,i)=>cols.map(c=>c[i]));
}
function cubicRoot(lo,hi){
 const f=x=>x**3n-9n*x*x*S+18n*x*S*S-6n*S**3n;
 let a=lo[0],b=hi[1],sa=f(a)>0n;
 if(sa===(f(b)>0n))throw Error("root bracket");
 while(b-a>2n){
   const m=(a+b)/2n, fm=f(m);
   if(fm===0n)return [m,m];
   if((fm>0n)===sa)a=m;else b=m;
 }
 return [a,b];
}
function quadratic(b,c){
 const d=sqrt(sub(pow(b,2),mul(I(4),c)));
 return [div(sub(neg(b),d),I(2)),div(add(neg(b),d),I(2))];
}

function setup(s,t){
 const a=div(add(ONE,s),I(2)),z=add(a,s);
 const avg=q=>div(value(J(q),z),z);
 const J0=nodal([s,t,ONE]), Z=prod(nodal([a]),J0), u=Array.from({length:4},(_,j)=>avg(pad(j,Z)));
 const D=sub(mul(u[0],u[2]),pow(u[1],2));
 const b1=div(sub(mul(u[1],u[2]),mul(u[0],u[3])),D);
 const b0=div(sub(mul(u[1],u[3]),pow(u[2],2)),D);
 return {a,z,avg,J0,b0,b1};
}
function tableau(s,t,c,data){
 const {a,z,avg,J0,b1}=data;
 const bStar=neg(add(b1,c)), g=div(ONE,z), h=sub(a,ONE), half=frac(1,2);
 const g1=sub(add(half,h),div(pow(h,2),I(2))), eta=mul(I(2),g1), Bs=mul(sub(ONE,s),sub(I(3),s)), r=div(s,I(3));
 const L=prod(nodal([a,c]),minus(J(J0),J0)), m0=avg(L), m1=avg(pad(1,L));
 const selector=u=>mul(add(sub(u,z),c),sub(mul(m0,sub(z,u)),m1));
 const cal=sub(mul(eta,Bs),mul(I(3),sub(sub(Bs,ONE),eta)));
 const Ld=u=>sub(mul(sub(Bs,ONE),sub(u,ONE)),mul(eta,sub(add(u,ONE),mul(I(2),s))));
 function affine(u){
   const p=div(mul(Ld(u),selector(r)),mul(sub(ONE,r),sub(a,r)));
   const q=div(mul(sub(u,a),selector(ONE)),sub(ONE,r));
   const v=div(mul(sub(u,ONE),selector(a)),sub(a,r));
   return sub(p,mul(div(cal,I(3)),div(sub(q,v),sub(ONE,a))));
 }
 const f0=affine(ZERO),d=div(neg(f0),sub(affine(ONE),f0));
 const seed=add(sub(pow(d,2),mul(add(s,I(3)),d)),s);
 const gd=div(mul(half,eta,sub(d,s),seed),Ld(d));
 const Ud=add(sub(gd,d),mul(half,pow(d,2)));
 const Vd=add(sub(mul(frac(2,3),add(ONE,d,div(sub(d,ONE),eta)),gd),pow(d,2)),div(pow(d,3),I(3)));
 const early=[ONE,a,s],v=div(I(2),sub(h,I(2)));
 const V=[[ONE,ZERO,ZERO,ZERO],[h,ONE,ZERO,ZERO],[sub(mul(I(2),h),v),v,ONE,ZERO]];
 const cards=early.map((_,i)=>lagrange(early,i));
 const G=[...V,[...cards.map(q=>dot(q,[sub(d,ONE),Ud,Vd])),ONE]].map(row=>scale(g,row));
 const R=[...V,[...cards.map(q=>sub(value(J(q),t),value(q,t))),ONE]].map(row=>scale(g,row));
 function projection(w,delta){
   const nodes=scale(g,[...early,w]), defs=scale(pow(g,2),[half,g1,ZERO,delta]);
   const bas=nodes.slice(0,3).map((_,i)=>lagrange(nodes.slice(0,3),i));
   const interp=v=>bas.reduce((q,P,i)=>plus(q,scale(v[i],P)),[]);
   const defPoly=interp(defs),pivot=sub(defs[3],value(defPoly,nodes[3]));
   return v=>{
     const q=interp(v);
     return minus(q,scale(div(sub(v[3],value(q,nodes[3])),pivot),defPoly));
   };
 }
 const pf=projection(d,gd),pr=projection(t,ZERO);
 const y=scale(g,[ONE,a,s,t,bStar,c]),x=y.map(u=>sub(ONE,u));
 const W=y.map((_,i)=>value(J(lagrange(y,i)),ONE));
 const ru=nodal([x[1],x[4],x[5]]);
 const ta=div(mul(sub(d,a),gd),mul(sub(a,ONE),half)), tb=div(neg(mul(sub(d,ONE),gd)),mul(sub(a,ONE),g1));
 const clean=q=>add(mul(ta,value(q,g)),mul(tb,value(q,mul(g,a))),value(q,mul(g,d)));
 const HF=[at(nodal([x[1],x[5]]),x[4]),at(nodal([x[1],x[4]]),x[5])]
   .map(q=>minus(q,scale(div(clean(q),clean(ru)),ru)));
 const KR=[at(nodal([y[2],y[3],y[4]]),y[0]),at(nodal([y[2],y[3],y[0]]),y[4])];
 const pairing=(q,P)=>add(...W.map((w,i)=>mul(w,value(q,x[i]),sub(value(J(P),y[i]),mul(g,value(P,y[i]))))));
 const t40=div(pairing(HF[0],KR[0]),W[4]),t50=div(pairing(HF[1],KR[0]),W[5]),t54=div(pairing(HF[1],KR[1]),W[5]);
 const site=[1,5,4,0,3,2,1,0], w=site.map((i,j)=>[0,3,6,7].includes(j)?mul(half,W[i]):W[i]);
 const Lmat=matrix(8,v=>{
   const old=[v[7],v[6],v[5],v[4]],O=apply(R,old),P=pr(old);
   const C=[mul(half,add(v[3],v[7])),mul(half,add(v[0],v[6])),v[5],v[4],v[2],v[1]];
   const E=y.map((u,i)=>sub(C[i],value(P,u)));
   const U=y.map((u,i)=>add(value(J(P),u),mul(g,E[i]),i===4?mul(t40,E[0]):ZERO,
       i===5?add(mul(t50,E[0]),mul(t54,E[4])):ZERO));
   return [sub(mul(I(2),U[1]),O[1]),U[5],U[4],sub(mul(I(2),U[0]),O[0]),O[3],O[2],O[1],O[0]];
 });
 const T=Lmat.map((row,i)=>row.map((_,j)=>mul(div(w[j],w[i]),Lmat[j][i])));
 const D=matrix(4,v=>{
   const P=pf(v),X=site.map(j=>value(P,x[j]));
   return minus(site.map(j=>value(J(P),x[j])),apply(T,X));
 });
 const A12=[...G.map(row=>[...row,...Array(8).fill(ZERO)]),...T.map((row,i)=>[...D[i],...row])];
 const b12=[ZERO,ZERO,ZERO,ZERO,...w], keep=[0,1,2,3,5,6,7,8,9,10,11];
 const A=keep.map(i=>keep.map(j=>add(A12[i][j],j===2?A12[i][4]:ZERO)));
 const b=keep.map(j=>add(b12[j],j===2?b12[4]:ZERO));
 return {A,b,g,z,d};
}

function binomial(n,i){
 let r=1n;
 for(let j=1;j<=i;j++)r=r*BigInt(n-j+1)/BigInt(j);
 return r;
}
function stability({A,b,g}){
 const n=b.length, Q=A.map((row,i)=>row.map((v,j)=>i===j?ZERO:div(v,g)));
 const weights=b.map(v=>div(v,g)), d=Array.from({length:n+1},(_,i)=>powPolynomial(i));
 function powPolynomial(i){return Array.from({length:i+1},(_,j)=>I((j%2?-1n:1n)*binomial(i,j)));}
 let v=b.map(()=>ONE), P=d[n];
 for(let k=1;k<=n;k++){P=plus(P,pad(k,scale(dot(weights,v),d[n-k])));v=apply(Q,v);}
 const sq=prod(P,P.map((u,i)=>i%2?neg(u):u));
 const full=Array.from({length:n+1},(_,j)=>sub(I(binomial(n,j)),j%2?neg(sq[2*j]):sq[2*j]));
 if(full.slice(0,5).some(([a,b])=>a>0n||b<0n))throw Error("low coefficients disagree with order");
 const H=[...Array(5).fill(ZERO),...full.slice(5)];
 const atInfinity=n%2?neg(P[n]):P[n];
 const atImag=x=>{
   const y=pow(mul(g,I(x)),2);
   return sub(ONE,div(value(H,y),pow(add(ONE,y),n)));
 };
 return {coefficients:H.slice(5),atInfinity,atImag};
}
function directImaginary({ A, b, g }, x) {
  const w = mul(g, I(x)), denominator = add(ONE, pow(w, 2));
  const real = [], imag = [];
  for (let i = 0; i < b.length; i++) {
    const earlier = A[i].slice(0, i);
    const a = sub(ONE, mul(I(x), dot(earlier, imag)));
    const c = mul(I(x), dot(earlier, real));
    real.push(div(sub(a, mul(w, c)), denominator));
    imag.push(div(add(c, mul(w, a)), denominator));
  }
  return add(pow(sub(ONE, mul(I(x), dot(b, imag))), 2), pow(mul(I(x), dot(b, real)), 2));
}

const results=[];
let i=0;
for(const [lo,hi] of [[frac(2,5),frac(1,2)],[I(2),I(3)],[I(6),I(7)]]){
 const s=cubicRoot(lo,hi);i++;
 let j=0;
 for(const t of quadratic(neg(add(s,I(3))),s)){
   j++;const setupData=setup(s,t);
   let k=0;
   for(const c of quadratic(setupData.b1,setupData.b0)){
     k++;const rk=tableau(s,t,c,setupData),{coefficients,atInfinity,atImag}=stability(rk);
     for (const x of [1, 2, 4, 8]) {
       const a=atImag(x), b=directImaginary(rk,x);
       if (a[0]>b[1] || b[0]>a[1]) throw Error("independent stability evaluations disagree");
     }
     const data={i,j,k,root:[bounds(s),bounds(t),bounds(c)],g:bounds(rk.g)};
     if(!positive(rk.g))throw Error("diagonal is not positive");
     // Check exact order independently of the order-nine stage floor.
     let chain = rk.b.map(() => ONE);
     for (let n = 0; n < 8; n++) chain = apply(rk.A, chain);
     const orderNineDefect = sub(dot(rk.b, chain), frac(1, 362880));
     if (!positive(orderNineDefect) && !negative(orderNineDefect))
       throw Error("order-nine chain defect is not separated from zero");
     if (i===2&&j===1){
       if(!coefficients.every(positive)||!inside(atInfinity,I(-1),ZERO))throw Error("stable branch not certified");
       results.push({...data,stable:true,h:coefficients.map(v=>bounds(v)),atInfinity:bounds(atInfinity)});
     } else {
       const trial=[1,2,4,8].filter(x=>positive(sub(atImag(x),ONE)));
       const x=trial.reduce((a,b)=>a===undefined||atImag(a)[0]<atImag(b)[0]?b:a,undefined);
       if(x===undefined)throw Error("failure missing");
       results.push({...data,stable:false,x,modulusSquared:bounds(atImag(x))});
     }
   }
 }
}
for(const r of results)console.log(JSON.stringify(r));
