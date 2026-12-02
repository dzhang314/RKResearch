// Reconstruct and verify 13-stage strict SDIRK tableaux in positive characteristic.
// Formulas from https://github.com/dzhang314/RKResearch/blob/f1c5e3292a59c205685ac67fb0d39da7e3b9950f/ai-generated/research/sdirk-nine-thirteen-real-upper/construct.py
function make(p,q,z){
 const md=x=>((x%p)+p)%p;
 const pow=(a,n)=>{let s=1;for(a=md(a);n;n>>=1,a=md(a*a))if(n&1)s=md(s*a);return s};
 const inv=a=>{if(!md(a))throw Error("nonunit");return pow(a,p-2)};
 const div=(a,b)=>md(a*inv(b));
 const sum=a=>md(a.reduce((r,x)=>r+x,0));
 const fac=Array.from({length:10},(_,i)=>[1,1,2,6,24,120,720,5040,40320,362880][i]);
 const choose=(n,k)=>fac[n]/fac[k]/fac[n-k];
 const mul=(a,b)=>Array.from({length:a.length+b.length-1},(_,i)=>sum(a.map((x,j)=>x*(b[i-j]??0))));
 const ev=(a,x)=>a.reduceRight((r,y)=>md(r*x+y),0);
 const solve=(a,b)=>{
  const n=a[0].length, E=a.map((r,i)=>[...r,b[i]].map(md)); let i=0;
  for(let j=0;j<n;j++){
   const k=E.findIndex((r,k)=>k>=i&&r[j]);if(k<0)continue;
   [E[k],E[i]]=[E[i],E[k]];
   const z=inv(E[i][j]);E[i]=E[i].map(x=>md(x*z));
   for(let k=0;k<E.length;k++) if(k!==i){const t=E[k][j];E[k]=E[k].map((x,l)=>md(x-t*E[i][l]));}
   i++;
  }
  if(i!==n||E.slice(i).some(r=>r[n]))throw Error("bad rank");
  return E.slice(0,i).map(r=>r[n]);
 };
 const I=md(7*q),T=md(I+2),c=md(3*q);
 const mm=Array.from({length:8},(_,n)=>Array.from({length:9-n},(_,k)=>{let w=0;for(let i=0;i<=n;i++)for(let j=0;j<=k;j++)w+=md(choose(n,i)*choose(k,j)*(-1)**(n-i+k-j)*md(fac[j]))*div(pow(T,i+j),fac[i+j+1]);return md(w);}));
 const L=Array.from({length:8},(_,k)=>Array.from({length:k+1},(_,i)=>{let w=0;for(let j=i;j<=k;j++)w+=div(choose(k,j)*choose(j,i)*(-1)**(k-j),fac[j]);return md(w);}));
 const mu=(j,f)=>{if(f.length>mm[j].length)throw Error("length");return sum(f.map((x,i)=>x*mm[j][i]));};
 const lam=mu(3,L[4]),P2=[md(z*z-6*z+3),md(z-6),1],U=mul([-1,-2,1],P2),uc=ev(U,c),w=div(mu(4,U),lam),Fc=div(uc,w);
 const g=mul([-c,1],L[3]),n0=mu(3,g),n1=mu(3,[0,...g]),j0=md(w*mu(3,L[3])-mu(3,U)),j1=md(w*mu(3,[0,...L[3]])-mu(3,[0,...U]));
 const eta=div(j1-4*q*j0,n1-4*q*n0),tilt=div(j0-n0*eta,lam),k2=mul([-w-eta*c,eta],L[3]),k=U.map((a,i)=>md(a+k2[i]+tilt*L[4][i])),D=mu(2,[0,...k]),Y=mu(2,[0,0,...k]);
 const aff=S=>{const rho=div(mu(2,mul(S,L[4])),lam),th=div(mu(2,mul(S,g))-rho*n0,n1-4*q*n0);return[md(rho-4*q*th),th];};
 const iso=f=>[P2,[0,...P2]].map(v=>md(Fc*f(v)-ev(v,c)*f(L[3])));
 const es=[[1],[0,1],[0,0,1]].map(px=>iso(v=>mu(3,mul(px,v))));
 const E=[...solve([0,1].map(i=>[es[0][i],es[1][i]]),es[2].map(x=>-x)),1];
 const de=tt=>{const S=[tt,md(-Y),D],B=aff(S);return iso(v=>md(mu(2,mul(S,v))-mu(3,mul(B,v))));};
 const d0=de(0),d1=de(1),j=d0.findIndex((x,i)=>x!==d1[i]);
 const tau=div(-d0[j],d1[j]-d0[j]);if(de(tau).some(x=>x))throw Error("delta");
 const S=[tau,md(-Y),D],B=aff(S);
 const blocks=[[0],[-1,2],[P2[0],md(-P2[1])],[c],[E[0],md(-E[1])],[div(tau,D),div(Y,D)]];
 const addB=(a,b)=>a.map((x,i)=>md(x+b[i]));const scaleB=(a,z)=>a.map(x=>md(x*z));const subB=(a,b)=>addB(a,scaleB(b,-1));
 const sc=(bl,t)=>bl.length===1?[md(t)]:[md(t),0];
 const mB=(bl,a,b)=>{if(bl.length===1)return[md(a[0]*b[0])];const [p,s]=bl,t=md(a[1]*b[1]);return[md(a[0]*b[0]-p*t),md(a[0]*b[1]+a[1]*b[0]+s*t)];};
 const iB=(bl,a)=>{if(bl.length===1)return[inv(a[0])];const [p,s]=bl,[a0,a1]=a,c=md(a0+s*a1),t=inv(a0*c+p*a1*a1);return[md(c*t),md(-a1*t)];};
 const dB=(bl,a,b)=>mB(bl,a,iB(bl,b));
 const eB=(bl,f,input)=>f.reduceRight((r,x)=>addB(sc(bl,x),mB(bl,input,r)),sc(bl,0));
 const valB=(bl,f)=>eB(bl,f,bl.length===1?[bl[0]]:[0,1]);
 const ct=t=>blocks.map(bl=>sc(bl,t));
 const vals=f=>blocks.map(bl=>valB(bl,f));
 const plus=(a,b)=>a.map((v,i)=>addB(v,b[i]));
 const minus=(a,b)=>a.map((v,i)=>subB(v,b[i]));
 const prod=(a,b)=>a.map((v,i)=>mB(blocks[i],v,b[i]));
 const scale=(a,t)=>a.map(v=>scaleB(v,t));
 const tr=a=>sum(a.map((v,i)=>v.length===1?v[0]:2*v[0]+blocks[i][1]*v[1]));
 const X=n=>vals([...Array(n).fill(0),1]);
 const read=(bl,v)=>{if(v.length===1)return v;const [p,s]=bl,[w,z]=v,d=md(s*s-4*p);return[div((s*s-2*p)*w-s*z,d),div(2*z-s*w,d)];};
 const res=(id,j,r,actual,scalar)=>read(blocks[id],blocks[id].map((_,n)=>md(mu(j,[...Array(n).fill(0),...scalar])-tr(prod(prod(r,actual),X(n))))));
 const old=psi=>{const out=ct(0);out[3]=[div(psi(L[3]),Fc)];out[2]=read(blocks[2],[0,1].map(k=>md(psi([...Array(k).fill(0),1])-out[3][0]*pow(c,k))));return out;};
 const R3=old(v=>mu(3,mul(E,v))),dd=old(v=>md(mu(2,mul(S,v))-mu(3,mul(B,v)))),R2=ct(0),F3=ct(0),F4=ct(0);
 for(const i of [2,3])R3[i]=dB(blocks[i],R3[i],valB(blocks[i],E));
 for(const i of [2,3])R2[i]=dB(blocks[i],addB(dd[i],mB(blocks[i],valB(blocks[i],B),R3[i])),valB(blocks[i],S));
 F3[3]=[Fc];
 for(const [id,j,r] of [[4,3,R3],[5,2,R2]]){
  const bl=blocks[id],W=res(id,j,r,ct(1),[1]),fg=res(id,j,r,F3,L[3]),w4=res(id,j,r,F4,L[4]);
  F3[id]=dB(bl,fg,W);F4[id]=dB(bl,w4,W);r[id]=W;
  if(id===4)R2[id]=dB(bl,mB(bl,valB(bl,B),W),valB(bl,S));
 }
 const lf=vals([I,-1]),lp=f=>blocks.map((bl,i)=>eB(bl,f,lf[i]));
 const V=scale(minus(prod(lp(L[2]),R3),prod(lp(L[3]),R2)),3),G4=minus(F4,vals(L[4]));
 const cols=[V,prod(lf,V),prod(lf,prod(lf,V)),prod(G4,minus(prod(minus(lf,ct(4)),R2),scale(R3,3)))].map(x=>x.flat());
 const rhs=scale(prod(G4,prod(lf,R2)),-4).flat(),ka=solve(rhs.map((_,i)=>cols.map(c=>c[i])),rhs)[3];

 const signedP=[md(I*I-2*I+ka-1),md(2-2*I),1];
 const b=ct(0),den=scale(prod(lf,plus(scale(lp(L[2]),2),ct(ka))),2);
 const num=plus(scale(prod(lf,R2),4),scale(minus(prod(minus(lf,ct(4)),R2),scale(R3,3)),ka));
 for(let i=1;i<6;i++)b[i]=dB(blocks[i],num[i],den[i]);
 blocks.push([signedP[0],md(-signedP[1])],[I]);
 for(const v of [R2,R3,F4,F3,b])v.push(sc(blocks[6],0),sc(blocks[7],0));
 for(const i of [6,7])F3[i]=valB(blocks[i],L[3]);
 const terminal=(f,model)=>{
   const m=[0,1,2].map(i=>md(mu(0,[...Array(i).fill(0),...model])-tr(prod(X(i),prod(b,f)))));
   const v=div(sum(signedP.map((x,i)=>x*m[i])),ev(signedP,I));
   return [read(blocks[6],[md(m[0]-v),md(m[1]-I*v)]),[v]];
 };
 const weights=terminal(ct(1),[1]),tail=terminal(F4,L[4]);
 for(const i of [0,1]){b[i+6]=weights[i];F4[i+6]=dB(blocks[i+6],tail[i],weights[i]);}
 const dualB=(bl,v)=>{
  if(bl.length===1)return v;
  const trB=u=>md(2*u[0]+bl[1]*u[1]);
  return [trB(v),trB(mB(bl,v,[0,1]))];
 };
 const dual=v=>v.flatMap((u,i)=>dualB(blocks[i],u));
 const cardinal=(j,ids)=>{
   const n=ids.reduce((v,i)=>v+blocks[i].length,0);
   const eq=Array.from({length:n},(_,k)=>ids.flatMap(i=>dualB(blocks[i],valB(blocks[i],[...Array(k).fill(0),1]))));
   const sol=solve(eq,mm[j].slice(0,n));
   const res=ct(0);let start=0;
   for(const i of ids){res[i]=sol.slice(start,start+blocks[i].length);start+=blocks[i].length;}
   return res;
 };
 const hex=vals([I,-1]),lag=f=>blocks.map((bl,i)=>eB(bl,f,hex[i]));
 const R4=cardinal(4,[1,2,3]),hf=X(1),src=ct(0);
 src[0]=[1];
 const F2=plus(vals(L[2]),scale(src,inv(2))),G3=minus(F3,vals(L[3]));
 const ins=[ct(1),hf,F2,F3,src,prod(hf,F2)];
 const outs=[hf,F2,F3,F4,plus(scale(G3,div(3,2)),src),scale(plus(F4,scale(prod(hf,F3),2)),inv(3))];
 const N=Array.from({length:13},()=>Array(13).fill(0));
 let r=1;
 for(let i=1;i<=4;i++){
   for(let ii=0;ii<blocks[i].length;ii++) {
     const taps=solve(ins.map(x=>x.slice(0,i).flat()),outs.map(x=>x[i][ii]));
     N[r+ii].splice(0,r,...taps);
   }
   r+=blocks[i].length;
 }
 if(r!==8)throw Error("early dimension");
 const R1=prod(b,hex),ds=minus(R2,prod(lag(L[2]),b));
 const W=[b,R1,R2,ds,prod(hex,R2)].map(dual);
 const Ar=[R1,R2,R3,scale(prod(hex,ds),inv(ka)),scale(plus(R4,scale(prod(hex,R3),2)),inv(3))].map(dual);
 for(let j=0;j<13;j++){
   const sol=solve(W.map(w=>w.slice(8)),Ar.map((a,k)=>md(a[j]-sum(N.slice(0,8).map((v,i)=>v[j]*W[k][i])))));
   for(let i=0;i<5;i++)N[8+i][j]=sol[i];
 }
 r=0;
 for(const bl of blocks) {
   for(let i=r;i<r+bl.length;i++)if(N[i].slice(r).some(Boolean))throw Error("not block explicit");
   r+=bl.length;
 }
 return {blocks,N,b,gamma:inv(T)};
}

function rootedTrees(maxOrder) {
 const trees=[{children:[],size:1,density:1}];
 for(let size=2;size<=maxOrder;size++) {
   const length=trees.length;
   function add(remaining,first,children,density) {
     if(remaining===0) {
       trees.push({children,size,density:size*density});
       return;
     }
     for(let i=first;i<length && trees[i].size<=remaining;i++){
       add(remaining-trees[i].size,i,[...children,i],density*trees[i].density);
     }
   }
   add(size-1,0,[],1);
 }
 return trees;
}
function toPhysical(p,{blocks,N,b,gamma},quadratic=false) {
 const md=x=>((x%p)+p)%p;
 const squares=new Map();
 for(let i=1;i<p;i++) { const v=md(i*i); if(!squares.has(v))squares.set(v,i); }
 let d=2;
 while(squares.has(d))d++;
 if(!quadratic)d=0;
 const add=([a,b],[c,e])=>[md(a+c),md(b+e)];
 const scale=([a,b],n)=>[md(a*n),md(b*n)];
 const sub=(a,b)=>add(a,scale(b,-1));
 const mp=([a,b],[c,e])=>[md(a*c+d*b*e),md(a*e+b*c)];
 const invPrime=a=>{let v=1,n=p-2; for(a=md(a);n;n>>=1,a=md(a*a))if(n&1)v=md(v*a);return v;};
 const div=(a,[b,c])=>{const x=md(b*b-d*c*c);if(!x)throw Error("singular clock pair");return scale(mp(a,[b,-c]),invPrime(x));};
 const pairs=blocks.map(bl=>{
   if(bl.length===1)return [[bl[0],0]];
   const [a,b]=bl,disc=md(b*b-4*a);
   let root=squares.has(disc)?[squares.get(disc),0]:null;
   if(root===null && quadratic)root=[0,squares.get(md(disc*invPrime(d)))];
   if(root===null||root.some(x=>x===undefined))throw Error("nonsplit pair");
   return [scale(sub([b,0],root),invPrime(2)),scale(add([b,0],root),invPrime(2))];
 });
 const outA=[],outB=[],clocks=[];
 let row=0;
 for(let i=0;i<blocks.length;i++) {
   for(const h of pairs[i]){
     outB.push(add([b[i][0],0],scale(h,b[i][1]??0)));
     clocks.push(scale(add([1,0],h),gamma));
     const flat=N[row].map((a,k)=>add([a,0],scale(h,pairs[i].length===2?N[row+1][k]:0)));
     const taps=[];
     let col=0;
     for(const roots of pairs){
       if(roots.length===1)taps.push(flat[col]);
       else {
         const [x,y]=roots, [a,b]=[flat[col],flat[col+1]];
         taps.push(div(sub(mp(y,a),b),sub(y,x)),div(sub(b,mp(x,a)),sub(y,x)));
       }
       col+=roots.length;
     }
     outA.push(taps.map((a,j)=>scale(add(a,[+(j===outA.length),0]),gamma)));
   }
   row+=pairs[i].length;
 }
 return {A:outA,b:outB,clocks,d};
}
function verify(p,{A,b,clocks,d},trees) {
 const md=x=>((x%p)+p)%p;
 const add=([a,b],[c,e])=>[md(a+c),md(b+e)];
 const mp=([a,b],[c,e])=>[md(a*c+d*b*e),md(a*e+b*c)];
 const same=(x,y)=>x[0]===y[0]&&x[1]===y[1];
 const zp=[0,0],one=[1,0],gamma=A[0][0];
 const dot=(u,v)=>u.reduce((r,x,i)=>add(r,mp(x,v[i])),zp);
 const apply=v=>A.map(r=>dot(r,v));
 if(same(gamma,zp)||A.some((r,i)=>!same(r[i],gamma)||r.slice(i+1).some(x=>!same(x,zp))||!same(r.reduce(add,zp),clocks[i])))throw Error("wrong matrix structure or clocks");
 const unit=b.map(()=>one),images=[];
 for(const {children,density} of trees) {
   const v=children.reduce((r,i)=>r.map((x,j)=>mp(x,images[i][j])),unit);
   if(!same(mp([md(density),0],dot(b,v)),one))throw Error("order condition");
   images.push(apply(v));
 }
 let chain=unit,fac=1;
 for(let n=1;n<=10;n++){
   if(n>1)chain=apply(chain);
   fac=md(fac*n);
 }
 const orderTenResidual=add(mp([fac,0],dot(b,chain)),[p-1,0]);
 return {orderTenResidual,distinctClocks:new Set(clocks.map(String)).size};
}

if (require.main === module) {
const [characteristic,q,z,quadratic]=process.argv.slice(2).length ? process.argv.slice(2).map(Number) : [193,143,172,0];
if(characteristic<11 || characteristic>=8000 || !Number.isInteger(characteristic)) throw Error("Expected a prime between 11 and 7999.");
for(let d=2;d*d<=characteristic;d++)if(characteristic%d===0)throw Error("Characteristic is composite.");
const treeList=rootedTrees(9);
if(treeList.length!==486)throw Error("Incorrect rooted-tree census");
const tableau=toPhysical(characteristic,make(characteristic,q,z),Boolean(quadratic));
const result=verify(characteristic,tableau,treeList);
if(result.orderTenResidual.every(x=>x===0))throw Error("The order-ten chain residual vanished");
console.log(JSON.stringify({characteristic,q,z,quadratic,checkedTrees:treeList.length,...result,tableau},null,2));
}
module.exports = { make, rootedTrees, toPhysical, verify };
