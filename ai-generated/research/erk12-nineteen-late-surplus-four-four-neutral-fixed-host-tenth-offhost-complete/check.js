
let p=797;
let tr=a=>{a=a.map(x=>((x%p)+p)%p);while(a.length>1&&!a.at(-1))a.pop();return a};
let add=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)));
let sc=(a,c)=>tr(a.map(x=>x*c));
let sub=(a,b)=>add(a,sc(b,-1));
let mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return tr(c)};
let pow=(x,n)=>{let y=1;x=((x%p)+p)%p;while(n){if(n%2)y=y*x%p;x=x*x%p;n=Math.floor(n/2)}return y};
let inv=x=>{if(!(((x%p)+p)%p))throw Error("zero inverse");return pow(x,p-2)};
let prod=xs=>xs.reduce((a,b)=>a*b%p,1);
let psum=xs=>xs.reduce(add,[0]),pprod=xs=>xs.reduce(mul,[1]);
let ev=(a,x)=>a.slice().reverse().reduce((v,y)=>(v*x+y)%p,0);
let hull=xs=>xs.reduce((f,x)=>mul(f,[-x,1]),[1]);
let J=a=>[0,...a.map((v,i)=>v*inv(i+1)%p)];
let der=a=>tr(a.slice(1).map((v,i)=>v*(i+1)));
let zero=a=>a.length===1&&a[0]===0;
let div=(a,b)=>{a=tr(a);b=tr(b);if(zero(b))throw Error("zero polynomial");let q=Array(Math.max(1,a.length-b.length+1)).fill(0);while(!zero(a)&&a.length>=b.length){let d=a.length-b.length,k=a.at(-1)*inv(b.at(-1))%p;q[d]=k;a=sub(a,[...Array(d).fill(0),...sc(b,k)])}return [tr(q),a]};
let ex=(a,b)=>{let [q,r]=div(a,b);if(!zero(r))throw Error("not exact division: "+r);return q};
let gcd=(a,b)=>{while(!zero(b)){let r=div(a,b)[1];a=b;b=r}return sc(a,inv(a.at(-1)))};
let pt=f=>{while(f.length>1&&zero(f.at(-1)))f.pop();return f};
let pa=(f,g)=>pt(Array.from({length:Math.max(f.length,g.length)},(_,i)=>add(f[i]||[0],g[i]||[0])));
let pc=(f,c)=>pt(f.map(x=>mul(x,c)));
let ps=(f,g)=>pa(f,pc(g,[-1]));
let pm=(f,g)=>{let out=Array.from({length:f.length+g.length-1},()=>[0]);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)out[i+j]=add(out[i+j],mul(f[i],g[j]));return pt(out)};
let pev=(f,x)=>f.slice().reverse().reduce((v,c)=>add(sc(v,x),c),[0]);
let pInt=(f,j=0)=>psum(f.map((c,i)=>sc(c,inv(i+j+1))));
let pd=(f,g)=>{f=pt(f.slice());let q=Array.from({length:Math.max(1,f.length-g.length+1)},()=>[0]);while(!(f.length===1&&zero(f[0]))&&f.length>=g.length){let d=f.length-g.length,c=ex(f.at(-1),g.at(-1));q[d]=c;f=ps(f,[...Array.from({length:d},()=>[0]),...pc(g,c)])}return [pt(q),f]};
let pex=(f,g)=>{let [q,r]=pd(f,g);if(!(r.length===1&&zero(r[0])))throw Error("nonzero nested rem");return q};
let fixed=(a,k,R)=>{
 let K=k*inv(a)%p,P=hull(R.filter(r=>r!==a&&r!==k).map(r=>r*inv(a)%p)),I=[0,1,2].map(j=>ev(J([...Array(j).fill(0),...P]),1));
 let b0=(I[0]-I[1]*inv(K))*inv(P[0])%p, b1=(I[2]*inv(K)-I[1])*inv(P[0])%p;
 let RR=R.filter(r=>r!==a&&r!==k).map(r=>(1-r+p)%p), h=(1-k+p)%p,PR=hull(RR),hp=ev(PR,h),PRd=der(PR),full=[0,1,...R];
 let omega=x=>{let f=hull(full.filter(y=>y!==x));return ev(J(f),1)*inv(ev(f,x))%p};
 let sum=RR.reduce((x,y)=>(x+y)%p,0),pair=(RR[0]*RR[1]+RR[0]*RR[2]+RR[1]*RR[2])%p,h2=h*h%p,h3=h2*h%p;
 let Z2=tr([h3*(h2-h*sum+pair)-h2*hp,h3*(h-sum)+9*h*hp,h3-6*hp]);
 let Ys=RR.map(r=>((1-r)*inv(a)%p+p)%p),cs=RR.map(r=>omega((1-r+p)%p)*r%p*r%p*(r-h)%p*(r-h)%p*ev(PRd,r)%p);
 return {K,P,I,b0,b1,RR,Z2,Ys,cs};
};


let md=x=>((x%p)+p)%p;
let Fp={c:md,add:(a,b)=>md(a+b),sub:(a,b)=>md(a-b),mul:(a,b)=>md(a*b),neg:a=>md(-a),inv,conj:a=>a,norm:a=>a};
let Fquad=(B,C)=>{
 // relation z^2=B*z+C, where B=-Z2[1]/Z2[2], C=-Z2[0]/Z2[2]
 let de=x=>[x%p,Math.floor(x/p)],enc=(a,b)=>md(a)+p*md(b);
 let addq=(x,y)=>{let[a,b]=de(x),[c,d]=de(y);return enc(a+c,b+d)};
 let subq=(x,y)=>{let[a,b]=de(x),[c,d]=de(y);return enc(a-c,b-d)};
 let mulq=(x,y)=>{let[a,b]=de(x),[c,d]=de(y);return enc(a*c+b*d*C,a*d+b*c+b*d*B)};
 let norm=x=>{let[a,b]=de(x);return md(a*a+a*b*B-b*b*C)};
 let conj=x=>{let[a,b]=de(x);return enc(a+b*B,-b)};
 let invq=x=>mulq(conj(x),md(inv(norm(x))));
 return {c:md,add:addq,sub:subq,mul:mulq,neg:x=>subq(0,x),inv:invq,norm,conj,gen:p};
};
let polyops=F=>{
 let t=a=>{while(a.length>1&&!a.at(-1))a.pop();return a};
 let a=(x,y)=>t(Array.from({length:Math.max(x.length,y.length)},(_,i)=>F.add(x[i]||0,y[i]||0)));
 let c=(x,v)=>t(x.map(a=>F.mul(a,v)));
 let s=(x,y)=>a(x,c(y,F.neg(1)));
 let m=(x,y)=>{let r=Array(x.length+y.length-1).fill(0);for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)r[i+j]=F.add(r[i+j],F.mul(x[i],y[j]));return t(r)};
 let e=(x,v)=>x.slice().reverse().reduce((u,q)=>F.add(F.mul(u,v),q),0);
 let d=(x,y)=>{x=t(x.slice());let q=Array(Math.max(1,x.length-y.length+1)).fill(0);while(x.some(v=>v)&&x.length>=y.length){let n=x.length-y.length,v=F.mul(x.at(-1),F.inv(y.at(-1)));q[n]=v;x=s(x,[...Array(n).fill(0),...c(y,v)])}return [t(q),x]};
 let ex=(x,y)=>{let[q,r]=d(x,y);if(r.some(v=>v))throw Error('poly exact division');return q};
 let integral=x=>x.reduce((u,v,i)=>F.add(u,F.mul(v,F.c(inv(i+1)))),0);
 let sum=xs=>xs.reduce(a,[0]),prod=xs=>xs.reduce(m,[1]);
 let hu=xs=>prod(xs.map(x=>[F.neg(x),1]));
 let interpolate=vs=>{let ans=[0],basis=[1];for(let i=0;i<vs.length;i++){let u=F.c(i),v=F.mul(F.sub(vs[i],e(ans,u)),F.inv(e(basis,u)));ans=a(ans,c(basis,v));basis=m(basis,[F.neg(u),1])}return ans};
 let det=A=>{
  let n=A.length,B=A.map(r=>r.slice()),d=1;
  for(let i=0;i<n;i++){
   let k=i;while(k<n&&!B[k][i])k++;if(k===n)return 0;
   if(k!==i){[B[k],B[i]]=[B[i],B[k]];d=F.neg(d)}
   let v=B[i][i];d=F.mul(d,v);let u=F.inv(v);
   for(let j=i+1;j<n;j++){let w=F.mul(B[j][i],u);if(!w)continue;for(let l=i;l<n;l++)B[j][l]=F.sub(B[j][l],F.mul(w,B[i][l]))}
  }
  return d;
 };
 let res=(f,g,m,n)=>{
  let A=Array.from({length:m+n},()=>Array(m+n).fill(0));
  for(let j=0;j<n;j++)for(let i=0;i<=m;i++)A[i+j][j]=f[i]||0;
  for(let j=0;j<m;j++)for(let i=0;i<=n;i++)A[i+j][n+j]=g[i]||0;
  return det(A);
 };
 return {t,a,c,s,m,e,d,ex,integral,sum,prod,hu,interpolate,res};
};
let stageFixed=(f,s)=>{
 let {P,K,I}=f,T=md(2*s),PS=ev(P,s),PT=ev(P,T),x=[0,1],x2=[0,0,1],x3=[0,0,0,1],x4=[0,0,0,0,1],x5=[0,0,0,0,0,1];
 let s2=md(s*s),s3=md(s2*s),s4=md(s3*s),s5=md(s4*s);
 let M1=sub(sc(x2,PS),sc(P,s2)),M2=sub(sc(x3,PS),sc(P,s3)),
  M3=sub(sc(x4,PS),sc(mul([T,-1],P),s3));
 let Rs=psum([sc(x5,PS),mul([-2*s5,0,s3],P),sc(M3,md(-5*inv(4)%p*md(3*s+K))),
   sc(M2,md(5*inv(3)%p*s%p*md(2*s+3*K))),sc(M1,md(-5*K%p*s2))]);
 let QN=md(-4*(PT+PS)),QD=md(3*PT);
 let D0p=sc(P,QD),D0=mul(D0p,hull([s,T]));
 let A=sub(sc(Rs,QD),sc(mul(P,[-s,1]),md(s4*QN)));
 let LN=psum([sc(A,md((K-s)*(K-T))),sc(mul(P,hull([s,T])),md((K-s)*s4%p*QN)),
  sc(D0,md(s3*md(K*K*inv(4)%p+5*K%p*s%p*inv(4)%p-13*s2%p*inv(6)%p)))]);
 LN=ex(LN,hull([s,T]));
 let delta=md(pow(K,5)*inv(4)%p-5*pow(K,4)%p*inv(4)%p*s%p+5*pow(K,3)%p*inv(3)%p*s2%p);
 return {LN,D0p,delta,PS,PT,T,s5,s4};
};
let makeFixed=(a,k,R)=>{
 let f=fixed(a,k,R),{K,P,I,RR,Z2,Ys,cs}=f,h=md(1-k),PR=hull(RR),PH=ev(PR,h),Lambda=md(h*ev(der(PR),h)%p*inv(PH)+2);
 let full=[0,1,...R],kk=hull(full.filter(y=>y!==k)),omega=ev(J(kk),1)*inv(ev(kk,k))%p;
 let Fh=md(-omega*pow(h,3)%p*PH%p*inv(Lambda));
 let ell=Ys.map(Y=>{let e=hull(Ys.filter(v=>v!==Y));return sc(e,inv(ev(e,Y)))});
 return {...f,h,Fh,ell,Lambda};
};
let evaluateS=(f,s,F,Z,needStage=true)=>{
 let {K,P,I,b0,b1,RR,Ys,cs,h,Fh,ell}=f,{LN,D0p,delta,PS,PT,T,s5,s4}=stageFixed(f,s);
 let O=polyops(F),c=F.c,am=F.add,sm=F.sub,mm=F.mul;
 let ds=Ys.map((Y,i)=>mm(c(md(cs[i]*(Y-s)%p*(Y-T))),sm(c(RR[i]),Z)));
 let JP=ds.reduce(mm,1);
 let V=O.sum(ell.map((e,i)=>O.c(e.map(c),ds.filter((_,j)=>i!==j).reduce(mm,1))));
 let PK=ev(P,K),VK=O.e(V,c(K)),FH=mm(c(Fh),sm(c(h),Z)),H=mm(FH,c(md((K-s)*(K-T))));
 let baseHK=[0,...hull([s,T])].map(c),baseH5=hull([s,T,K]).map(c);
 let Ovals=[],Evals=[],Rvals=[];
 let maxz=needStage?12:3;
 for(let z=0;z<=maxz;z++){
  let pz=ev(P,z),vz=O.e(V,c(z));
  let B=sm(mm(c(md(P[2]+z)),vz),mm(c(pz),V[2]||0));
  let C=am(sm(mm(c(P[1]),vz),mm(c(pz),V[1]||0)),mm(c(z),B));
  if(sm(mm(c(P[0]),vz),mm(c(pz),V[0]||0))!==mm(c(-z),C))throw Error('Dbar remainder');
  let D2=[C,B,vz],A=sm(mm(c(pz),VK),mm(c(PK),vz)),BB=sm(mm(H,A),mm(JP,c(pz)));
  let H5=O.m(baseH5,D2),HK=O.m(baseHK,D2);
  if(z<=2)Ovals.push(am(O.integral(H5),mm(c(md(K*s%p*md(b0*T+b1))),C)));
  if(z<=3){
   let left=sm(mm(mm(mm(FH,c(md(-(K-z)*PK%p*(T-K)))),O.integral(HK)),1),
               mm(BB,c(md(T*I[1]-I[2]))));
   let e=am(mm(c(md(6*PT%p*delta)),left),
            mm(JP,c(md(4*K%p*PK%p*s4%p*pz%p*md(I[2]-K*I[1])))));
   Evals.push(e);
  }
  if(needStage){
   let st=O.s(O.c(LN.map(c),mm(JP,c(md(PK*pz)))),
             O.c(D0p.map(c),mm(c(md(delta*PS)),BB)));
   Rvals.push(O.res(D2,st,2,3));
  }
 }
 let op=O.interpolate(Ovals),ep=O.interpolate(Evals);
 if(op.length>3||ep.length>4)throw Error('z degree cap');
 let q1=O.res(op,ep,2,3);
 let rpoly=needStage?O.ex(O.interpolate(Rvals),O.m(P.map(c),P.map(c))):[0];
 if(rpoly.length>7)throw Error('saturated stage z degree');
 let q2=needStage?O.res(op,rpoly,2,6):0;
 return [q1,q2];
};
let allNorms=(a,k,R)=>{
 let f=makeFixed(a,k,R),[C,B,A]=f.Z2;
 if(f.Z2.length!==3||!A||!md(B*B-4*A*C))throw Error('tail degree/discriminant');
 let roots=Array.from({length:p},(_,x)=>x).filter(x=>ev(f.Z2,x)===0);
 let V1=[],V2=[];
 let mode;
 if(roots.length===2){
  mode='split';for(let s=0;s<=232;s++){let a0=evaluateS(f,s,Fp,roots[0]),a1=evaluateS(f,s,Fp,roots[1]);
   if(s<=84)V1.push(md(a0[0]*a1[0]));V2.push(md(a0[1]*a1[1]));}
 }else if(roots.length===0){
  mode='quad';let F=Fquad(md(-B*inv(A)),md(-C*inv(A)));
  for(let s=0;s<=232;s++){let rr=evaluateS(f,s,F,F.gen);if(s<=84)V1.push(F.norm(rr[0]));V2.push(F.norm(rr[1]));}
 }else throw Error('bad tail');
 return {f,R1:polyops(Fp).interpolate(V1),R2:polyops(Fp).interpolate(V2),mode};
};

let R=Array.from({length:p},(_,x)=>x).filter(x=>ev([-1,20,-120,300,-330,132],x)===0);
if(JSON.stringify(R)!==JSON.stringify([91,237,399,561,707]))throw Error('fixed roots');
for(let i=2;i*i<=p;i++)if(p%i===0)throw Error('prime');
let rows=[],counts={split:0,quad:0},pp=(f,n)=>pprod(Array(n).fill(f));
for(let a of R)for(let k of R)if(a!==k){
 let {f,R1,R2,mode}=allNorms(a,k,R),PS=f.P,PT=f.P.map((c,j)=>c*pow(2,j)%p),KT=[f.K,-2];
 counts[mode]++;
 if(gcd(PS,PT).length!==1||!ev(PS,f.K*inv(2)%p)||!ev(PS,f.K))throw Error('fixed guards');
 let factor=pprod([pp(PS,10),pp(PT,8),pp(KT,4)]),sat=ex(R1,factor);
 if(JSON.stringify([R1.length-1,sat.length-1,R2.length-1])!==JSON.stringify([84,26,232]))
  throw Error('norm degree caps');
 if(gcd(sat,R2).length!==1)throw Error('parameter common root');
 rows.push([R1.at(-1),sat.at(-1),R2.at(-1),ev(PS,f.K*inv(2)%p),ev(PS,f.K),f.Lambda,f.Z2[2]]);
}
let products=rows[0].map((_,i)=>prod(rows.map(r=>r[i])));
if(rows.length!==20||counts.split!==9||counts.quad!==11||JSON.stringify(products)!==
 JSON.stringify([294,784,41,703,525,256,188]))throw Error('census products');
console.log('mod797 all20 ordered fixed pairs: 9 split tails, 11 irreducible quadratic tails; fixed guards703,525,256,188');
console.log('norm degrees84,26,232; raw/saturated first and saturated second leader products294,784,41; all20 gcds1');
