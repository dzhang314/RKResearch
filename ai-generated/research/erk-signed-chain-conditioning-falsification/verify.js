
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division by zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
const zero=q(0),one=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const aq=a=>q(abs(a[0]),a[1]),sq=a=>mul(a,a),gt=(a,b)=>sub(a,b)[0]>0n,ge=(a,b)=>sub(a,b)[0]>=0n;

const pow=(a,n)=>{let v=one;while(n--)v=mul(v,a);return v};
const fact=n=>{let v=1n;for(let j=2;j<=n;j++)v*=BigInt(j);return v};
const assert=(x,m)=>{if(!x)throw Error(m)};
function blank(){return{rows:[],b:[]}}
function append(T,row=[],b=zero){let i=T.rows.length;T.rows.push(row);T.b.push(b);return i}
function sumTabs(...Ts){
 let T=blank();
 for(let U of Ts){let off=T.rows.length;for(let i=0;i<U.rows.length;i++)append(T,U.rows[i].map(([j,a])=>[off+j,a]),U.b[i]);}
 return T;
}
function scaled(T,A,b){return{rows:T.rows.map(r=>r.map(([j,a])=>[j,mul(A,a)])),b:T.b.map(w=>mul(b,w))}}
function chainBase(p){
 let T=blank();
 for(let l=0;l<p;l++){
   let w=q(1,fact(l+1));if(l<p-1)w=sub(w,q(1,fact(l+2)));
   append(T,l?[[l-1,one]]:[],w);
 }
 return T;
}
// Positive order-four row-one witness (see exact local quadrature argument).
function positiveT4(){
 let T=blank();append(T,[],q(1,6));
 for(const[x,B]of [[q(1,2),q(2,3)],[one,q(1,6)]]){
   append(T,[[0,x]],mul(B,q(1,4)));
   let c=append(T,[[0,mul(x,q(1,3))]]);
   let p=append(T,[[c,mul(x,q(2,3))]]);
   append(T,[[p,x]],mul(B,q(3,4)));
 }
 return T;
}
function unroll(T,h){
 let U=blank();
 function addStage(i,depth){
   let row=[];
   if(depth>0)for(let [j,a]of T.rows[i])if(a[0]!==0n)row.push([addStage(j,depth-1),a]);
   return append(U,row,zero);
 }
 for(let i=0;i<T.rows.length;i++)if(T.b[i][0]!==0n){
   let j=addStage(i,h);U.b[j]=T.b[i];
 }
 return U;
}
function heightDiff(T,h){return sumTabs(unroll(T,h),scaled(unroll(T,h-1),one,q(-1)))}
function lagrangeWeights(h,d,p){
 let N=p-h,res=[];
 for(let j=1;j<=N;j++){
   let poly=[one];
   for(let l=1;l<=N;l++)if(l!==j){
     let next=Array(poly.length+1).fill(zero),den=q(j-l);
     for(let m=0;m<poly.length;m++){
       next[m]=add(next[m],div(mul(poly[m],q(-l)),den));
       next[m+1]=add(next[m+1],div(poly[m],den));
     }
     poly=next;
   }
   res.push(div(poly[d-h],pow(q(j),h)));
 }
 for(let l=h;l<p;l++){
   let x=res.reduce((s,w,j)=>add(s,mul(w,pow(q(j+1),l))),zero);
   assert(x[0]===BigInt(l===d)&&x[1]===1n,"Vandermonde");
 }
 return res;
}
function build(T,p,M){
 const B=chainBase(p),D=sumTabs(T,scaled(B,one,q(-1))),blocks=[B];
 for(let h=1;h<p-1;h++){
   let diff=heightDiff(D,h);
   for(let d=h+1;d<p;d++){
     let u=lagrangeWeights(h,d,p);
     for(let j=0;j<u.length;j++)if(u[j][0]!==0n){
       blocks.push(scaled(diff,mul(M,q(j+1)),div(u[j],pow(M,d))));
     }
   }
 }
 return sumTabs(...blocks);
}
function Av(T,v){return T.rows.map(row=>row.reduce((s,[j,a])=>add(s,mul(a,v[j])),zero))}
function vA(T,v){
 let out=Array(T.rows.length).fill(zero);
 for(let i=0;i<T.rows.length;i++)for(let[j,a]of T.rows[i])out[j]=add(out[j],mul(v[i],a));
 return out;
}
const dot=(a,b)=>a.reduce((s,w,i)=>add(s,mul(w,b[i])),zero);
function chainConditions(T,p){
 const n=T.rows.length,vs=[Array(n).fill(one)],ls=[T.b];
 for(let l=1;l<p;l++){vs.push(Av(T,vs[l-1]));ls.push(vA(T,ls[l-1]));}
 let cond=[];
 for(let j=1;j<=p;j++){
   let mass=T.b.reduce((s,b,i)=>add(s,aq(mul(b,vs[j-1][i]))),zero);
   if(j>1)for(let i=0;i<n;i++)for(let[c,a]of T.rows[i]){
     let d=zero;for(let l=0;l<=j-2;l++)d=add(d,mul(ls[l][i],vs[j-2-l][c]));
     mass=add(mass,aq(mul(a,d)));
   }
   cond.push(mul(q(fact(j)),mass));
 }
 return cond;
}
function order4(T){
 let n=T.rows.length,onev=Array(n).fill(one),c=Av(T,onev),Ac=Av(T,c),cp=n=>c.map(x=>pow(x,n));
 let expr=[onev,c,cp(2),Ac,cp(3),c.map((x,i)=>mul(x,Ac[i])),Av(T,cp(2)),Av(T,Ac)];
 let f=[1,2,3,6,4,8,12,24];
 for(let i=0;i<8;i++)assert(sub(mul(q(f[i]),dot(T.b,expr[i])),one)[0]===0n,"order4 tree "+i);
 let chain=onev;for(let j=0;j<4;j++)chain=Av(T,chain);assert(dot(T.b,chain)[0]===0n,"not exact order4");
}
const maxq=(a,b)=>gt(a,b)?a:b;
function demo(M){
 const T=positiveT4();order4(T);
 const U=build(T,4,q(M));order4(U);assert(U.rows.every(r=>r.length<=1),"row cap");
 const cond=chainConditions(U,4),eta=cond.reduce((s,x,j)=>maxq(s,sub(x,q(j+1))),zero);
 const c=Av(U,Array(U.rows.length).fill(one)),bc=U.b.reduce((s,x,i)=>add(s,aq(mul(x,pow(c[i],3)))),zero);
 const bush=mul(q(16),bc); // exact relative Jacobian for row-one four-vertex bush
 return {M,stages:U.rows.length,eta:eta.join("/"),M_eta:mul(q(M),eta).join("/"),bush:bush.join("/")};
}

function homogeneity(){
 const p=4,T=positiveT4(),B=chainBase(p),D=sumTabs(T,scaled(B,one,q(-1)));
 const co=Array.from({length:p},()=>new Map()),bush=new Map();
 const ins=(m,e,a)=>m.set(e,add(m.get(e)||zero,a));
 for(let h=1;h<p-1;h++){
   let diff=heightDiff(D,h);
   for(let d=h+1;d<p;d++){
     let u=lagrangeWeights(h,d,p);
     for(let j=0;j<u.length;j++)if(u[j][0]!==0n){
       let Q=scaled(diff,q(j+1),u[j]),cond=chainConditions(Q,p);
       cond.forEach((x,n)=>ins(co[n],n-d,x));
       let c=Av(Q,Array(Q.rows.length).fill(one)),bc=Q.b.reduce((s,x,i)=>add(s,aq(mul(x,pow(c[i],3)))),zero);
       ins(bush,3-d,mul(q(16),bc));
     }
   }
 }
 let c=Av(B,Array(B.rows.length).fill(one)),bc=B.b.reduce((s,x,i)=>add(s,aq(mul(x,pow(c[i],3)))),zero);
 ins(bush,0,mul(q(16),bc));
 const expected=[new Map([[-2,q(20)],[-3,q(29,3)]]),new Map([[-1,q(32)],[-2,q(20)]]),new Map([[-1,q(12)]]),new Map()];
 for(let i=0;i<4;i++){
   const ex=expected[i],keys=new Set([...co[i].keys(),...ex.keys()]);
   for(const e of keys)assert(sub(co[i].get(e)||zero,ex.get(e)||zero)[0]===0n,"homogeneous chain "+i+" exponent "+e);
 }
 const eb=new Map([[0,q(188)],[1,q(384)]]);
 for(const e of new Set([...bush.keys(),...eb.keys()]))assert(sub(bush.get(e)||zero,eb.get(e)||zero)[0]===0n,"bush homogeneous coefficient");
}
homogeneity();
const receipts=["PASS: homogeneous coefficients for all four signed chain sensitivities and the bush; fixed row-one pattern."];
for(const M of [1,2,4,16,256,2**20]){
 const r=demo(M),expectedEta=add(div(q(32),q(M)),div(q(20),pow(q(M),2))),expectedBush=add(q(188),mul(q(384),q(M)));
 assert(r.stages===226&&r.eta===expectedEta.join("/")&&r.bush===expectedBush.join("/"),"sample family");
 receipts.push("M="+M+": "+r.stages+" stages, all 8 tree weights exact; eta="+r.eta+", bush condition="+r.bush+".");
}
const receipt=receipts.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
