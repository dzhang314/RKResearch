
function testPrime(p){
 const mod=x=>((x%p)+p)%p,c=x=>[mod(x)],X=[0,1],P=(a,n)=>{let r=1;a=mod(a);while(n){if(n&1)r=mod(r*a);a=mod(a*a);n>>=1;}return r;},
 inv=x=>{if(mod(x)===0)throw Error("bad pole");return P(x,p-2);};
 const canon=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
 const add=(a,b)=>canon(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0))));
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j]);return canon(r)};
 const sc=(a,b)=>mul(a,c(b)),sub=(a,b)=>add(a,sc(b,-1));
 const ev=(a,x)=>a.reduceRight((s,y)=>mod(s*x+y),0);
 const dp=(a,b)=>{a=[...a];let q=Array(Math.max(0,a.length-b.length+1)).fill(0);if(!b.length)throw Error("0 polynomial");
  const k=inv(b[b.length-1]);while(a.length>=b.length){let j=a.length-b.length,w=mod(a[a.length-1]*k);q[j]=w;
    for(let i=0;i<b.length;i++)a[j+i]=mod(a[j+i]-w*b[i]);a=canon(a);
  }return [canon(q),a];
 };
 const quot=(a,b)=>{const [q,r]=dp(a,b);if(r.length)throw Error("nonexact "+r);return q;};
 const gcd=(a,b)=>{while(b.length){let [q,r]=dp(a,b);[a,b]=[b,r];}return a.length?sc(a,inv(a[a.length-1])):[];};
 const h=inv(2),xh=sub(X,c(h)),xm=sub(X,[1]),Q=add(mul(X,xm),c(inv(5)));
 const D=[-1,20,-120,300,-330,132].map(mod);
 const R=Array.from({length:p},(_,i)=>i).filter(a=>ev(D,a)===0);
 if(R.length!==5||R.includes(0)||R.includes(1))return {p,R};
 const all=[];
 for(const z of R){
  try{
   const F=[0,...D.map((x,i)=>mod(x*P(z,i+1)))];
   const H=ev(F,h);
   const [A=0,B=0]=dp(F,Q)[1];
   const Kbar=add(sc(xh,5*(2*A+B)),c(B*h));
   const J=quot(F,mul(X,xm));
   const Fd=sub(sub(J,sc(mul(mul(mul(X,xm),xh),Kbar),50)),sc(mul(mul(X,sub([1],X)),Q),320*H));
   const Dl=quot(Fd,mul(Q,xh));
   const Cl=quot(add(F,sc(mul(mul(mul(X,X),X),mul(mul(xm,xm),xm)),64*H)),mul(mul(X,xm),xh));
   const dd=mod(-Dl[0]*inv(Dl[1]));
   const G=sub(sc(mul(mul(xh,X),xm),2),sub(X,c(dd)));
   const L=sub(sc(Kbar,25),sc(xh,128*H));

const HR=add(sc(xh,Dl[1]),sc(add(sc(Kbar,-5),sc(sub(sc(X,2),[1]),64*H*inv(5))),5*inv(1-dd)));
const ff=mod(-HR[0]*inv(HR[1]));
const A1=mod(h-dd),B1=mod(h*dd);
const step=[mod(B1*(ff-1)),mod(A1*ff+B1)];
all.push({z,H,Dl,dd,Cl,G,L,HR,ff,step,gG:gcd(Cl,G),gL:gcd(Cl,L),gStep:gcd(Cl,step)});

  }catch(e){all.push({z,error:String(e)});}
 }
 return {p,R,all};
}

const res=testPrime(113);
const table=res.all.map(j=>[j.z,j.H,j.Dl[1],j.dd,j.Cl[3],j.L[1],j.HR[1],j.ff,j.step[1],j.gG,j.gL,j.gStep]);
const expected=[
 [7,46,47,64,84,75,102,63,43,[1],[1],[1]],
 [21,110,17,19,57,20,106,106,26,[1],[1],[1]],
 [57,1,107,18,59,89,79,49,112,[1],[1],[1]],
 [93,45,69,97,49,103,43,73,10,[1],[1],[1]],
 [107,63,73,58,56,48,56,3,26,[1],[1],[1]]
];
if(JSON.stringify(table)!==JSON.stringify(expected)) throw Error(JSON.stringify(res));
if(typeof text==="function") text([113,table]); else console.log(JSON.stringify([113,table]));
