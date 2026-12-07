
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
let host3=(a,k,R)=>{
 let {K,P,I,b0,b1,RR,Z2,Ys,cs}=fixed(a,k,R),s=K,T=2*s%p;
 let B1=(b0+b1*inv(T))%p,PT=ev(P,T),S=(s*ev(der(P),T)+PT)%p;
 let v=[0,1],qv=tr([P[0],P[1],P[2]+T]),Dbar=[sc(mul(v,[T,-1]),-P[0]),mul([-T,1],[P[0],P[1]]),qv];
 if(qv.length!==3||!PT)throw Error("qv leading or PT");
 let H4=pm(pm(Dbar,[[-T],[1]]),[[-K],[1]]),n=pInt(H4,1),d=sub(pInt(H4),sc(H4[0],B1));
 let Dg=gcd(n,d);
 if(d.length!==3||n.length!==3||Dg.length!==1)throw Error('d,n degree or gcd');
 if(!zero(div(sub(n,[0,...d]),P)[1]))throw Error('n-vd not divisible by P');
 // All denominators in Jbar cleared
 let DJ=sc(mul([0,0,1],[T,-1]),3*PT%p*PT%p);
 let L=[[ -2*S*T%p, (PT+2*S)%p], [(S*T-s*PT)%p,-S]];
 L=L.map(tr);
 let DH=Dbar.map((c,j)=>sc(c,pow(s,j)));
 let Jbar=pm(DH,L);
 let Qbar=pa([sc(DJ,7*inv(3)%p),sc(DJ,-2)],pex(pa(Jbar,[sc(DJ,inv(3))]),[[-2+p],[1]]));
 let Bbar=pa([sc(DJ,-26*inv(15)%p),DJ,sc(DJ,inv(5))],pc(Qbar,[4*inv(5)%p]));
 let Fbar=pa(pc([[0],[0],[0],[4*inv(3)%p],[p-1],[inv(5)]],sc(P,3*pow(s,3)%p*PT%p*PT%p)),pm(P.map((c,j)=>[c*pow(s,j)%p]),Bbar));
 let Q=pex(Fbar,pm(DH,[[p-2],[1]]));
 if(Q.length!==3||Q.some(c=>c.length>2))throw Error('Q degree');
 // multiply denominator (s d)^2
 let E=psum(Q.map((c,j)=>pprod([c,...Array(j).fill(n),...Array(2-j).fill(sc(d,s))])));
 let cc=Ys.map((Y,i)=>sc(mul(pev(Dbar,Y),sub(sc(d,Y),n)),cs[i]*(Y-T)%p));
 let G=[[0],[0],[0]];
 for(let [i,j,w] of [[0,1,Ys[1]-Ys[0]],[0,2,Ys[0]-Ys[2]],[1,2,Ys[2]-Ys[1]]]){
  let h=mul([RR[i],-1],[RR[j],-1]),z=sc(mul(cc[i],cc[j]),w);
  for(let k=0;k<3;k++)G[k]=add(G[k],sc(z,h[k]));
 }
 if(Z2.length!==3||!Z2[2])throw Error('tail leader');
 let [C,B,A]=Z2;let r0=sub(G[0],sc(G[2],C*inv(A)%p)),r1=sub(G[1],sc(G[2],B*inv(A)%p));
 let Res=psum([sc(mul(r0,r0),A),sc(mul(r0,r1),-B),sc(mul(r1,r1),C)]);
 let csat=cc.map(c=>ex(c,P));
 if(csat.some(c=>c.length>2))throw Error('saturated C degree');
 let ResSat=ex(Res,pprod([P,P,P,P]));
 if(ResSat.length!==5||Res.length!==17)throw Error('P resultant degree');
 
 let ZK=(T*I[1]-I[2])*inv(K)*inv(T-K)%p, ZT=(I[2]-K*I[1])*inv(T)*inv(T-K)%p;
 let Wbar=sc(P,3*pow(s,3)%p*PT%p*PT%p);
 let Lbar=sub(pev(Qbar,1),sc(DJ,2*inv(3)%p));
 let Theta=add(sc(Lbar,ev(P,K)),sc(Wbar,2*inv(3)%p));
 let Xi=sub(sc(Lbar,ZK),sc(Wbar,4*inv(3)%p*inv(PT)%p*ZT%p));
 let HK=pm(pm(Dbar,[[0],[-T],[1]]),[sc(n,-1),d]);
 let M=pInt(HK),den=pev(HK,K);
 let E8=sub(mul(Theta,M),mul(Xi,den));
 return {Dg,E,E8,Res,ResSat,Q,d,n,qv,Z2,PT};
};

let R=Array.from({length:p},(_,x)=>x).filter(x=>ev([-1,20,-120,300,-330,132],x)===0);
if(JSON.stringify(R)!==JSON.stringify([91,237,399,561,707]))throw Error('fixed roots');
for(let i=2;i*i<=p;i++)if(p%i===0)throw Error('prime');
let rows=[];
for(let a of R)for(let k of R)if(a!==k){
 let z=host3(a,k,R);
 if(z.E.length!==6||z.E8.length!==8||z.ResSat.length!==5)throw Error('parameter degrees');
 if(gcd(z.E,z.ResSat).length!==1||gcd(z.E8,z.ResSat).length!==1)throw Error('parameter gcd');
 rows.push([z.d.at(-1),z.n.at(-1),z.qv.at(-1),z.PT,z.Z2[2],z.ResSat.at(-1),z.E8.at(-1),z.E.at(-1)]);
}
if(rows.length!==20)throw Error('census');
let products=rows[0].map((_,i)=>prod(rows.map(r=>r[i])));
if(JSON.stringify(products)!==JSON.stringify([682,335,411,402,188,653,179,109]))throw Error('products');
console.log('mod797 all20 fixed pairs: d,n quadratics gcd1; qv,PT,tail units');
console.log('d,n,qv,PT,tail leader products682,335,411,402,188');
console.log('guard-saturated P quartic, host8 degree7, host9 degree5: leaders653,179,109; all40 gcds1');
