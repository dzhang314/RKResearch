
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
let det3=f=>add(add(mul(f[0][0],sub(mul(f[1][1],f[2][2]),mul(f[1][2],f[2][1]))),
 sc(mul(f[0][1],sub(mul(f[1][0],f[2][2]),mul(f[1][2],f[2][0]))),-1)),
 mul(f[0][2],sub(mul(f[1][0],f[2][1]),mul(f[1][1],f[2][0]))));
let tailPrimitive=(f,g)=>{let [C,B,A]=g,r=div(f,g)[1],r0=r[0],r1=r[1]||0;return ((A*r0%p*r0-B*r0%p*r1+C*r1%p*r1)%p+p)%p};
let hostFixed=(a,k,R)=>{
 let f=fixed(a,k,R),{K,P,I,RR,Z2,Ys,cs}=f,h=(1-k+p)%p,PR=hull(RR),PH=ev(PR,h),Lambda=(h*ev(der(PR),h)%p*inv(PH)+2)%p;
 let full=[0,1,...R],kk=hull(full.filter(y=>y!==k)),omega=ev(J(kk),1)*inv(ev(kk,k))%p;
 let Fh=((-omega*pow(h,3)%p*PH%p*inv(Lambda))%p+p)%p;
 return {...f,h,Fh,Lambda};
};

let makeExt=()=>{
 let ns=Array.from({length:p-1},(_,i)=>i+1).find(x=>pow(x,(p-1)/2)===p-1);
 let F=Fquad(0,ns),O=polyops(F),rootTable=Array(p).fill(-1);for(let i=0;i<p;i++)rootTable[i*i%p]=i;
 let roots2=q=>{
  if(q.length!==3||!q[2])throw Error('degree2');
  let [C,B,A]=q,d=md(B*B-4*A*C),t;
  if(rootTable[d]>=0)t=rootTable[d];else {let u=rootTable[d*inv(ns)%p];if(u<0)throw Error('sqrt');t=p*u}
  let m=F.c(inv(2*A));let xs=[F.mul(F.add(F.c(-B),t),m),F.mul(F.sub(F.c(-B),t),m)];
  if(xs.some(x=>O.e(q.map(F.c),x)))throw Error('root');
  return xs;
 };
 return {F,O,roots2,ns};
};
let silentRepeat=(a,k,R,E)=>{
 let f=hostFixed(a,k,R),{K,P,I,b0,b1,RR,Ys,cs,Z2,h,Fh}=f,{F,O,roots2}=E, c=F.c,am=F.add,sm=F.sub,mm=F.mul,iv=F.inv,di=(a,b)=>F.mul(a,F.inv(b));
 let s=K*inv(2)%p,PS=ev(P,s),PK=ev(P,K),g=tr([-s*s%p*P[0],-s%p*(s*P[1]+P[0])%p,(pow(s,3)+PS)%p]);
 let rr=roots2(g),zz=roots2(Z2),vals=[],guard=[];
 let ell=Ys.map(Y=>{let ff=hull(Ys.filter(y=>y!==Y));return sc(ff,inv(ev(ff,Y)))});
 for(let r of rr)for(let Z of zz){
  let rq=[r,sm(F.neg(r),c(s)),1];rq[0]=mm(c(s),r); // D_c=(Y-s)(Y-r)
  let D=Ys.map((Y,i)=>mm(mm(c(cs[i]),sm(c(RR[i]),Z)),O.e(rq,c(Y))));
  let JP=D.reduce(mm,1),V=O.sum(ell.map((f,i)=>O.c(f.map(c),D.filter((_,j)=>i!==j).reduce(mm,1))));
  let FH=mm(c(Fh),sm(c(h),Z)),H=mm(FH,O.e(rq,c(K))),VK=O.e(V,c(K));
  let ZK=di(sm(mm(r,c(I[1])),c(I[2])),mm(c(K),sm(r,c(K))));
  let ZT=di(c(md(I[2]-K*I[1])),mm(r,sm(r,c(K))));
  let B1=am(c(b0),di(c(b1),r));
  let v=di(r,c(s)),W=di(O.e(P.map(c),r),c(PS));
  let Dv=O.e([0,0,0,c(5*inv(3)%p),c(-5*inv(4)%p),c(inv(4))],v);
  let eta=di(F.neg(Dv),W),Dk=c(4*inv(3)%p);
  let guards=[r,sm(r,c(s)),sm(r,c(K)),W,JP,PS,PK,sm(r,c(2*s%p))];
  if(guards.some(x=>!x))throw Error('guard');
  guard.push(guards.reduce(mm,1));
  let baseH5=O.m([c(-K),1],rq),baseHK=O.m([0,1],rq);
  let ov=[],evs=[];
  for(let z=0;z<=3;z++){
   let pz=ev(P,z),vz=O.e(V,c(z)),bb=sm(mm(c(P[2]+z),vz),mm(c(pz),V[2]||0)),cc=am(sm(mm(c(P[1]),vz),mm(c(pz),V[1]||0)),mm(c(z),bb));
   let d2=[cc,bb,vz],A=sm(mm(c(pz),VK),mm(c(PK),vz)),B=sm(mm(H,A),mm(JP,c(pz)));
   let H5=O.m(baseH5,d2),HK=O.m(baseHK,d2);
   if(z<=2)ov.push(sm(O.integral(H5),mm(B1,H5[0]||0)));
   let e=F.neg(am(am(mm(mm(mm(mm(Dk,FH),c(md((K-z)*PK%p*PS))),O.integral(HK)),1),
     mm(mm(mm(Dk,B),ZK),c(md(K*PS)))),mm(mm(mm(mm(eta,ZT),JP),c(md(pz*K%p*PK))),1)));
   evs.push(e);
  }
  let op=O.interpolate(ov),ep=O.interpolate(evs),res=O.res(op,ep,2,3);
  vals.push(res);
 }
 return {vals,guard,leader:g[2],tail:Z2[2]};
};

let silentRepeat11=(a,k,R,E)=>{
 let f=hostFixed(a,k,R),{K,P,I,b0,b1,RR,Ys,cs,Z2,h,Fh}=f,{F,O,roots2}=E, c=F.c,am=F.add,sm=F.sub,mm=F.mul,di=(a,b)=>F.mul(a,F.inv(b));
 let s=K*inv(2)%p,PS=ev(P,s),PK=ev(P,K),g=tr([-s*s%p*P[0],-s%p*(s*P[1]+P[0])%p,(pow(s,3)+PS)%p]);
 let rr=roots2(g),zz=roots2(Z2),vals=[],denoms=[];
 let ell=Ys.map(Y=>{let ff=hull(Ys.filter(y=>y!==Y));return sc(ff,inv(ev(ff,Y)))});
 for(let r of rr)for(let Z of zz){
  let DC=[mm(c(s),r),F.neg(am(r,c(s))),1];
  let D=Ys.map((Y,i)=>mm(mm(c(cs[i]),sm(c(RR[i]),Z)),O.e(DC,c(Y))));
  let JP=D.reduce(mm,1),V=O.sum(ell.map((f,i)=>O.c(f.map(c),D.filter((_,j)=>i!==j).reduce(mm,1))));
  let FH=mm(c(Fh),sm(c(h),Z)),H=mm(FH,O.e(DC,c(K))),VK=O.e(V,c(K));
  let ZK=di(sm(mm(r,c(I[1])),c(I[2])),mm(c(K),sm(r,c(K))));
  let ZT=di(c(md(I[2]-K*I[1])),mm(r,sm(r,c(K))));
  let B1=am(c(b0),di(c(b1),r));
  let u=di(r,c(s)),W=di(O.e(P.map(c),r),c(PS));
  let Du=O.e([0,0,0,c(5*inv(3)%p),c(-5*inv(4)%p),c(inv(4))],u);
  let eta=di(F.neg(Du),W),Dk=c(4*inv(3)%p);
  let hc=O.m(DC,P.map(c)),hv=O.m(DC,V);
  let C0=sm(mm(mm(Dk,FH),sm(O.integral(hc),mm(B1,hc[0]))),mm(mm(Dk,H),ZK)); // RHS term Dk*H*PK*ZK/PK
  let C1=sm(sm(mm(mm(Dk,FH),sm(O.integral(hv),mm(B1,hv[0]))),
                di(mm(mm(Dk,sm(mm(H,VK),JP)),ZK),c(PK))),
              di(mm(mm(eta,ZT),JP),c(PS)));
  if(C0)throw Error('constant not zero');
  if(!C1)throw Error('paid linear coefficient zero');
  vals.push(C1);denoms.push(JP);
 }
 return {vals,denoms};
};
let hostThree=(a,k,R)=>{
 let {K,P,RR,Ys,cs,Z2,h,Fh,Lambda}=hostFixed(a,k,R),s=K*inv(2)%p,PK=ev(P,K),PS=ev(P,s);
 let S=(PK+s*ev(der(P),K))%p;
 if(!PS||!S)return {guard:[PS,S]};
 let C=Ys.map((Y,i)=>sc([RR[i],-1],cs[i]*Y%p*Y%p*(Y-K)));
 C.push(sc([h,-1],-4*Fh%p*pow(s,3)%p*PK%p*inv(S)));
 let Y=[...Ys,K],G=det3([1,2,3].map(j=>[0,1,2].map(i=>sub(sc(C[0],pow(Y[0],i)),sc(C[j],pow(Y[j],i))))));
 return {guard:[PS,S],G,result:tailPrimitive(G,Z2),tail:Z2[2],Lambda};
};

let R=Array.from({length:p},(_,x)=>x).filter(x=>ev([-1,20,-120,300,-330,132],x)===0);
if(JSON.stringify(R)!==JSON.stringify([91,237,399,561,707]))throw Error('fixed roots');
for(let d=2;d*d<=p;d++)if(p%d===0)throw Error('prime');
let ext=makeExt(),three=[],dup=[],eleven=[],ds=[],dt=[];
if(ext.ns!==2)throw Error('extension nonsquare');
for(let a of R)for(let k of R)if(a!==k){
 let z=hostThree(a,k,R);if(!z.result)throw Error('three-model determinant');
 three.push(z);
 let f=hostFixed(a,k,R),s=f.K*inv(2)%p,P=f.P,PS=ev(P,s),
   g=tr([-s*s%p*P[0],-s%p*(s*P[1]+P[0])%p,(pow(s,3)+PS)%p]);
 ds.push(md(g[1]*g[1]-4*g[0]*g[2]));
 dt.push(md(f.Z2[1]**2-4*f.Z2[0]*f.Z2[2]));
 let m=silentRepeat(a,k,R,ext);if(m.vals.some(u=>!u))throw Error('duplicate tenth resultant');
 dup.push(m);eleven.push(silentRepeat11(a,k,R,ext));
}
let ps3=[prod(three.map(r=>r.result)),prod(three.map(r=>md(r.guard[0]))),
 prod(three.map(r=>md(r.guard[1]))),prod(three.map(r=>r.tail)),prod(three.map(r=>r.Lambda))];
if(three.length!==20||JSON.stringify(ps3)!==JSON.stringify([643,703,414,188,256]))throw Error('three receipts');
let q=dup.flatMap(x=>x.vals),guards=dup.flatMap(x=>x.guard),e=eleven.flatMap(x=>x.vals),j=eleven.flatMap(x=>x.denoms);
let prods=[prod(dup.map(x=>x.leader)),prod(ds),prod(dt),prod(guards.map(ext.F.norm)),
 prod(q.map(ext.F.norm)),prod(e.map(ext.F.norm)),prod(j.map(ext.F.norm))];
if(q.length!==80||e.length!==80||JSON.stringify(prods)!==JSON.stringify([517,100,515,780,6,372,307]))throw Error('duplicate receipts');
console.log('mod797 all20 fixed pairs: three conforming model determinant product643; p(s), stationarity denominator, tail, Lambda products703,414,188,256');
console.log('duplicate7/6 all80 quadratic residue pairs over F797²: g leader517, g/tail discriminants100,515; guards780');
console.log('tenth resultant norm product6; eleventh linear coefficient norm product372; pool product307');
