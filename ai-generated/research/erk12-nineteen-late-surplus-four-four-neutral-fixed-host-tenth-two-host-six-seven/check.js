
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

let bz=()=>[[0]],bo=()=>[[1]],constant=c=>[[((c%p)+p)%p]],bs=c=>[tr(c)],br=[[0],[1]],bsum=xs=>xs.reduce(pa,bz()),bprod=xs=>xs.reduce(pm,bo());
let bsc=(f,c)=>pc(f,[c]);
let bzero=f=>f.length===1&&zero(f[0]);
let ytr=f=>{while(f.length>1&&bzero(f.at(-1)))f.pop();return f};
let ya=(f,g)=>ytr(Array.from({length:Math.max(f.length,g.length)},(_,i)=>pa(f[i]||bz(),g[i]||bz())));
let yc=(f,c)=>ytr(f.map(v=>pm(v,c)));
let ys=(f,g)=>ya(f,yc(g,constant(-1)));
let ym=(f,g)=>{let out=Array.from({length:f.length+g.length-1},bz);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)out[i+j]=pa(out[i+j],pm(f[i],g[j]));return ytr(out)};
let yi=(f,j=0)=>bsum(f.map((v,i)=>bsc(v,inv(i+j+1))));
let ye=(f,x)=>f.slice().reverse().reduce((v,c)=>pa(pm(v,x),c),bz());
let yd=(f,g)=>{if(JSON.stringify(g.at(-1))!==JSON.stringify(bo()))throw Error('nonmonic');let q=Array.from({length:Math.max(1,f.length-g.length+1)},bz);f=ytr(f.slice());while(!(f.length===1&&bzero(f[0]))&&f.length>=g.length){let d=f.length-g.length,c=f.at(-1);q[d]=c;f=ys(f,[...Array.from({length:d},bz),...yc(g,c)])}return [ytr(q),f]};
let yp=(f,g)=>{let[q,r]=yd(f,g);if(!(r.length===1&&bzero(r[0])))throw Error('nonexact mono');return q};
let pevalhom=(f,x,z,m=f.length-1)=>bsum(f.map((c,j)=>bprod([c,...Array(j).fill(x),...Array(m-j).fill(z)])));
let bp=(f,n)=>bprod(Array(n).fill(f));
let ppow=(f,n)=>pprod(Array(n).fill(f));
let dim=f=>[Math.max(...f.map(c=>c.length-1)),f.length-1];
let rnorm=(f,g)=>{
 let [c,b,a]=g,m=f.length-1;
 if(m===0)return mul(a,mul(f[0],f[0])); // necessary even if some common guard
 let basis=[[[1],[0]],[[0],[1]]];for(let j=2;j<=m;j++){let[u,v]=basis.at(-1);basis.push([sc(mul(c,v),-1),sub(mul(a,u),mul(b,v))])}
 let U=[0],V=[0];for(let j=0;j<=m;j++){
  let d=ppow(a,m-1-Math.max(0,j-1));let[u,v]=basis[j];U=add(U,pprod([f[j],d,u]));V=add(V,pprod([f[j],d,v]));
 }
 return psum([mul(a,mul(U,U)),sc(mul(b,mul(U,V)),-1),mul(c,mul(V,V))]);
};
let setup=(a,k,R)=>{
 let f=fixed(a,k,R),{K,P,I,b0,b1}=f,S=[0,1],T=[0,2],h3=add(P,[0,0,0,1]),g=[sc([0,0,1],-P[0]),sc(mul(S,[P[0],P[1]]),-1),h3];
 let F3=pm(pm([sc(S,-1),[1]],[sc(T,-1),[1]]),[[-K+p],[1]]);
 let [L0,L1,L2]=[0,1,2].map(j=>pInt(F3,j));
 let n=[L2,sc(L1,-1)],d=[L1,sc(add(L0,add(sc([0,0,1],2*b0*K%p),sc(S,b1*K%p))),-1)];
 return {...f,S,T,h3,g,n,d};
};
let Pgate=(f)=>{
 let {K,P,I,RR,Ys,cs,Z2,S,T,n,d}=f;
 let C=Ys.map((Y,i)=>bsc(bprod([bs([Y,-1]),[[Y],[p-1]],bs([Y,-2]),ps(bsc(d,Y),n)]),cs[i]));
 let G=[bz(),bz(),bz()];
 for(let[i,j,w]of[[0,1,Ys[1]-Ys[0]],[0,2,Ys[0]-Ys[2]],[1,2,Ys[2]-Ys[1]]]){
  let h=mul([RR[i],-1],[RR[j],-1]),z=bsc(pm(C[i],C[j]),w);
  for(let k=0;k<3;k++)G[k]=pa(G[k],bsc(z,h[k]));
 }
 let [cc,bb,aa]=Z2,r0=ps(G[0],bsc(G[2],cc*inv(aa)%p)),r1=ps(G[1],bsc(G[2],bb*inv(aa)%p));
 return bsum([bsc(pm(r0,r0),aa),bsc(pm(r0,r1),-bb),bsc(pm(r1,r1),cc)]);
};
let head=(f)=>{
 let {P,S,T,n,d}=f,Ps=P,Pt=P.map((c,j)=>c*pow(2,j)%p),Tr=ps(bs(T),br);
 let DJ=bsc(bprod([Tr,Tr,bs(Pt)]),3);
 let L0=bsc(pm(Tr,bs(Pt)),-1);
 let L1=ps(pm([[0,5],[p-2]],bs(Pt)),bsc(pm(Tr,bs(Ps)),4));
 let Jbar=ym(ym([constant(-1),bo()],[bsc(br,-1),bs(S)]),[ps(L0,bsc(L1,2)),L1]);
 let Qbar=ya([bsc(DJ,7*inv(3)%p),bsc(DJ,-2)],yp(ya(Jbar,[bsc(DJ,inv(3))]),[constant(-2),bo()]));
 return {DJ,Qbar,Pt};
};
let E9=(f,headData)=>{
 let {K,P,S,T,n,d}=f,{DJ,Qbar,Pt}=headData;
 let Bbar=ya([bsc(DJ,-26*inv(15)%p),DJ,bsc(DJ,inv(5))],yc(Qbar,constant(4*inv(5)%p)));
 let Fbar=ya(yc([bz(),bz(),bz(),constant(4*inv(3)%p),constant(-1),constant(inv(5))],pm(bs(P),DJ)),
              ym(P.map((c,j)=>bs(sc([ ...Array(j).fill(0),1],c))),Bbar));
 // exact monic divide by (X-1)(X-2), then pseudo-divide by sX-r.
 let H=yp(Fbar,[constant(2),constant(-3),bo()]);
 if(H.length>4)throw Error('quotient deg');
 let q=[bz(),bz(),bz()],r=H.slice();while(r.length<4)r.push(bz());
 // pseudo division exactly 3 iterations; multiply by s at each leading step
 for(let k=3;k>=1;k--){
  let lead=r[k];q=q.map(c=>pc(c,S));q[k-1]=pa(q[k-1],lead);
  r=r.map(c=>pc(c,S));
  r[k]=ps(r[k],pc(lead,S));
  r[k-1]=pa(r[k-1],pm(lead,br));
 }
 return {E:pevalhom(q,n,pc(d,S),2),q,rem:r[0]};
};
let E8=(f,headData)=>{
 let{K,P,I,S,T,n,d}=f,{DJ,Qbar,Pt}=headData;
 let Lbar2=pa(pevalhom(Qbar,constant(K),bs(S),2),
              pc(DJ,[(K*K*inv(4))%p,(5*K*inv(4))%p,(-13*inv(6))%p]));
 let Lbar5=pc(Lbar2,[0,0,0,1]);
 let V=pc(DJ,mul(P,[pow(K,5)*inv(4)%p,-5*pow(K,4)*inv(4)%p,5*pow(K,3)*inv(3)%p]));
 // V=(5/4)p(s) DJ * (K^5/5-K^4 s+4K^3 s²/3)
 let Theta=pc(pa(bsc(Lbar5,ev(P,K)),V),sc(mul(T,[-K,2]),K));
 let etaH=pc(pm(ps(bs(T),br),ps(bs(T),br)),sc(mul(P,[0,0,0,0,0,1]),-4));
 let Xi=pa(pc(Lbar5,mul(T,[-I[2],2*I[1]])),bsc(etaH,K*(I[2]-K*I[1])%p));
 let HK=ym(ym(ym([bz(),bo()],[bsc(bs(T),-1),bo()]),[pm(bs(S),br),bsc(pa(bs(S),br),-1),bo()]),[bsc(n,-1),d]);
 return ps(pm(Theta,yi(HK)),pm(Xi,ye(HK,constant(K))));
};

let R=Array.from({length:p},(_,x)=>x).filter(x=>ev([-1,20,-120,300,-330,132],x)===0);
if(JSON.stringify(R)!==JSON.stringify([91,237,399,561,707]))throw Error('fixed roots');
for(let i=2;i*i<=p;i++)if(p%i===0)throw Error('prime');
let re=(f,g)=>{if(f.length<2)throw Error('positive r degree needed');return ex(rnorm(f,g),ppow(g[2],f.length-2))};
let rows=[],ratioProducts=[],tail=[];
for(let a of R)for(let k of R)if(a!==k){
 let f=setup(a,k,R),hd=head(f),M=Pgate(f),e9=E9(f,hd),e8=E8(f,hd);
 if(f.Z2.length!==3||!f.Z2[2])throw Error('tail leader');
 tail.push(f.Z2[2]);
 let Pt=f.P.map((c,j)=>c*pow(2,j)%p);
 if(gcd(f.P,Pt).length!==1)throw Error('fixed ratio2');
 ratioProducts.push(prod(R.filter(r=>r!==a&&r!==k).map(r=>ev(Pt,r*inv(a)%p))));
 if(JSON.stringify(dim(M))!==JSON.stringify([16,8])||
    JSON.stringify(dim(e9.E))!==JSON.stringify([14,6])||
    JSON.stringify(dim(e8))!==JSON.stringify([16,4]))throw Error('bidegrees');
 let Nm=re(M,f.g),N9=ex(re(e9.E,f.g),ppow(f.P,2)),N8=ex(re(e8,f.g),ppow(f.P,2));
 let Nd=re(f.d,f.g),Nn=re(f.n,f.g),Delta=sub(mul(f.n[0],f.d[1]),mul(f.n[1],f.d[0]));
 if(JSON.stringify([Nm.length-1,N9.length-1,N8.length-1,Delta.length-1,Nd.length-1,Nn.length-1])!==
    JSON.stringify([56,40,38,4,7,7]))throw Error('resultant degrees');
 if(gcd(Nm,N9).length!==1||gcd(Nm,N8).length!==1||gcd(gcd(Delta,Nd),Nn).length!==1)throw Error('resultant common root');
 rows.push([Nm.at(-1),N9.at(-1),N8.at(-1),Delta.at(-1),Nd.at(-1),Nn.at(-1)]);
}
if(rows.length!==20)throw Error('census');
let products=rows[0].map((_,i)=>prod(rows.map(r=>r[i])));
if(JSON.stringify(products)!==JSON.stringify([652,485,14,701,548,548])||prod(ratioProducts)!==610||prod(tail)!==188)throw Error('products');
console.log('mod797 all20 fixed pairs; no P-root ratio2, product610; tail leaders188');
console.log('scalar degeneracy degree4/7/7 leader products701,548,548; all triple gcds1');
console.log('P resultant degree56 leader652; saturated host9/8 degrees40/38 leaders485,14; all40 gcds1');
