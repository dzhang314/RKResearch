"use strict";

function ck(ok,why) { if (!ok) throw new Error(why); }
function field(p) {
    const f=x=>((x%p)+p)%p;
    const add=(a,b)=>f(a+b), mul=(a,b)=>f(a*b), neg=a=>f(-a);
    function pow(a,k){let r=1;while(k){if(k%2)r=mul(r,a);a=mul(a,a);k=Math.floor(k/2);}return r;}
    const inv=a=>{const b=pow(a,p-2);ck(mul(a,b)===1,"zero base denominator");return b;};
    return {lift:f,z:0,o:1,add,mul,neg,inv,norm:x=>x,base:null};
}
function quad(E,f0,f1) {
    const {add:A,mul:M,neg:N,z,o}=E;
    const add=([a,b],[c,d])=>[A(a,c),A(b,d)];
    const neg=([a,b])=>[N(a),N(b)];
    const mul=([a,b],[c,d])=>{
        const k=M(b,d);
        return [A(M(a,c),N(M(f0,k))),A(A(M(a,d),M(b,c)),N(M(f1,k)))];
    };
    function norm0([a,b]){return A(M(a,A(a,N(M(f1,b)))),M(f0,M(b,b)));}
    function inv(x) {
        const [a,b]=x, r=E.inv(norm0(x));
        return [M(A(a,N(M(f1,b))),r),M(N(b),r)];
    }
    return {lift:a=>[a,z],z:[z,z],o:[o,z],t:[z,o],add,mul,neg,inv,norm:x=>E.norm(norm0(x)),base:E};
}
function ops(F) {
    const {add:A,mul:M,neg:N,inv:I,z,o}=F;
    const C=n=>F.base?F.lift(ops(F.base).C(n)):F.lift(n);
    const sum=(...a)=>a.reduce(A,z), mul=(...a)=>a.reduce(M,o);
    const sub=(a,b)=>A(a,N(b)), sc=(a,n)=>M(a,C(n)), rat=(a,n)=>M(a,I(C(n)));
    const div=(a,b)=>M(a,I(b)), pw=(a,n)=>mul(...Array(n).fill(a));
    const zero=a=>F.base? a.every(x=>ops(F.base).zero(x)):a===0;
    const norm=F.norm;
    const tr=a=>{const b=a.slice();while(b.length&&zero(b[b.length-1]))b.pop();return b;};
    function pSum(...arr) {
        return arr.reduce((a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>A(a[i]??z,b[i]??z))),[]);
    }
    const pScale=(a,k)=>tr(a.map(v=>M(v,k))), pNeg=a=>pScale(a,N(o));
    const pSub=(a,b)=>pSum(a,pNeg(b));
    function times(a,b){
        if(!a.length||!b.length)return [];
        const r=Array(a.length+b.length-1).fill(z);
        a.forEach((x,i)=>b.forEach((y,j)=>{r[i+j]=A(r[i+j],M(x,y));}));return tr(r);
    }
    const pMul=(...a)=>a.reduce(times,[o]);
    const pPow=(a,n)=>pMul(...Array(n).fill(a));
    const pRat=(a,n)=>pScale(a,I(C(n))), pSc=(a,n)=>pScale(a,C(n));
    const pEv=(a,s)=>a.reduceRight((u,v)=>A(M(u,s),v),z);
    const pc=a=>tr([a]), x=[z,o], cn=n=>pc(C(n));
    const factor=a=>[N(a),o];
    function pDivExact(a,b) {
        let rem=a.slice(), q=Array(Math.max(0,a.length-b.length+1)).fill(z);
        ck(!zero(b[b.length-1]),"zero polynomial leader");
        const lead=I(b[b.length-1]);
        while(rem.length>=b.length) {
            const j=rem.length-b.length, c=M(rem[rem.length-1],lead);
            q[j]=c;
            rem=pSub(rem,[...Array(j).fill(z),...pScale(b,c)]);
        }
        ck(!rem.length,"nonzero exact quotient remainder");
        return tr(q);
    }
    function det(rows){
        if(!rows.length)return o;
        return sum(...rows[0].map((b,j)=>{
            const v=M(b,det(rows.slice(1).map(row=>row.filter((_,k)=>k!==j))));
            return j%2 ? N(v):v;
        }));
    }
    function resultant(f,g,m,n){
        ck(f.length===m+1&&g.length===n+1,"degree drop");
        return det(Array.from({length:m+n},(_,j)=>Array.from({length:m+n},(_,k)=>{
            const i=j<n ? m + j - k : n + j - n - k;
            const q=j<n?f:g;
            return q[i]??z;
        })));
    }
    function interp(nodes,values){
        const pols=nodes.map((u,i)=>{
            const oth=nodes.filter((_,j)=>j!==i);
            return pScale(pMul(...oth.map(factor)),div(values[i],mul(...oth.map(v=>sub(u,v)))));
        });
        return pSum(...pols);
    }
    return {C,sum,mul,sub,sc,rat,div,pw,zero,norm,z,o,A,M,N,I,
        tr,pSum,pScale,pNeg,pSub,pMul,pPow,pRat,pSc,pEv,pc,x,cn,factor,pDivExact,det,resultant,interp};
}


function makeCore(p) {
 const F=field(p), U=ops(F);
 const {C,sum,mul,sub,div,pEv,pMul,pPow,pc,pSub,pScale,pSum,cn,x}=U;
 const d5=[-1,20,-120,300,-330,132].map(C);
 const roots=Array.from({length:p},(_,i)=>pEv(d5,i)===0?i:null).filter(i=>i!==null);
 ck(roots.length===5,"fixed roots not split");
 function qr(f,g) {
    let r=f.slice(),q=[];
    while(r.length>=g.length && r.length) {
      const j=r.length-g.length,c=div(r[r.length-1],g[g.length-1]);
      const k=[...Array(j).fill(0),c];
      q=pSum(q,k);r=pSub(r,pMul(k,g));
    }
    return [q,r];
 }
 function gcd(f,g) {
   let a=f,b=g;
   while(b.length) [a,b]=[b,qr(a,b)[1]];
   return a.length?pScale(a,F.inv(a[a.length-1])):[];
 }
 const rows=[];
 for (const a of roots) for (const e of roots) if (a!==e) {
   const t=div(a,C(2)), E=div(e,t), A=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const FF=[0,...d5.map((d,i)=>mul(d,U.pw(t,i+1)))];
   const js=(f,z)=>sum(...f.map((r,j)=>div(mul(r,U.pw(z,j+1)),C(j+1))));
   const jE=js(FF,E),jA=js(FF,A);
   const pf=f=>sub(mul(jE,js(f,A)),mul(jA,js(f,E)));
   const cc=q=>pf(pMul(x,U.factor(A),U.factor(E),q));
   const m=Array.from({length:4},(_,j)=>cc(pPow(x,j)));
   const P=pMul(...roots.filter(z=>z!==a&&z!==e).map(z=>[F.neg(z),t]));
   const pn=pScale(P,F.inv(pEv(P,C(1))));
   const [p0,p1,p2,p3]=pn;
   const J=js(pMul(U.factor(A),pn),E), Lam=js(pMul(x,U.factor(A),pn),E);
   const two=pMul(U.factor(C(1)),U.factor(A));
   const fsLin=j=>[js(pMul(pPow(x,j+1),two),E),F.neg(js(pMul(pPow(x,j),two),E))];
   const D1=fsLin(1),D2=fsLin(2),D0=pSum(fsLin(0),[div(Lam,p0),F.neg(div(J,p0))]);
   const uS=pMul(x,U.factor(E)),vS=pScale(pn,sub(C(1),E));
   const N=j=>pSub(pMul(uS,[m[j+1],F.neg(m[j])]),pScale(vS,sub(m[j+1],m[j])));
   const Ns=[N(0),N(1),N(2)];
   const det=pSub(pMul(Ns[1],D0),pMul(D1,Ns[0]));
   const un=pSub(pMul(D0,Ns[2]),pMul(D2,Ns[0]));
   const vn=pSub(pMul(D1,Ns[2]),pMul(D2,Ns[1]));
   const tauN=pScale(pSum(pMul([m[3],F.neg(m[2])],det),U.pNeg(pMul([m[2],F.neg(m[1])],un)),pMul([m[1],F.neg(m[0])],vn)),F.inv(sub(C(1),E)));
   const Ks=[ [sub(m[3],m[2]),sub(m[1],m[2])], [sub(m[2],m[1]),sub(m[0],m[1])] ];
   const det2=pPow(det,2);
   const PuN=pSub(pScale(det2,p0),pSum(pScale(pMul(vn,det),p2),pScale(pMul(un,vn),p3)));
   const PvN=pSum(pScale(det2,p1),pScale(pMul(un,det),p2),pScale(pSub(pPow(un,2),pMul(vn,det)),p3));
   const F0N=pSum(pMul(Ks[0],PuN),pMul(Ks[1],pSum(pScale(pMul(un,det),F.neg(p0)),pScale(pMul(vn,det),F.neg(p1)),pScale(pPow(vn,2),p3))),pMul(tauN,vn));
   const F1N=pSum(pMul(Ks[0],PvN),pMul(Ks[1],PuN),U.pNeg(pMul(tauN,pSub(un,pScale(det,E)))));
   const zero=pSub(pMul(Ks[0],D1),pMul(Ks[1],D2));
   rows.push({a,e,A,E,t,FF,js,cc,pn,J,Lam,D0,D1,D2,Ns,det,det2,un,vn,tauN,Ks,PuN,PvN,F0N,F1N,zero});
 }
 return {F,U,qr,gcd,rows};
}

function alg(F,U,qr,gcd,f) {
  const m=f.length-1,o=F.o,z=F.z;
  const normf=U.pScale(f,F.inv(f[m]));
  const {pSum,pMul,pNeg,pScale}=U;
  const rem=f=>qr(f,normf)[1];
  const mul=(a,b)=>rem(pMul(a,b));
  const add=pSum, neg=pNeg;
  function inv(f) {
    let old=normf,r=f,o0=[],o1=[o];
    while(r.length) {
       const [q,rn]=qr(old,r);
       const on=U.pSub(o0,pMul(q,o1));
       old=r;r=rn;o0=o1;o1=on;
    }
    ck(old.length===1&&old[0]!==z,"nonunit in algebra");
    return rem(pScale(o0,F.inv(old[0])));
  }
  return {base:F,lift:a=>a===z?[]:[a],z:[],o:[o], t:[z,o],add,neg,mul,inv,norm:x=>x,rem};
}
function verify(p) {
 const K=makeCore(p);
 const {F,U,qr,gcd,rows}=K;
 const out=[];
 for(const v of rows) {
  const {a,e,E,pn,D1,D2,det,un,vn,F0N,F1N,zero,js}=v;
  const f0=U.pDivExact(F0N,U.pPow(U.factor(F.o),2)),f1=U.pDivExact(F1N,U.pPow(U.factor(F.o),2));
  ck(f0.length===8&&f1.length===8,"cleared degree loss");
  const A=alg(F,U,qr,gcd,f0),M=ops(A);
  A.inv(A.rem(vn)); // pooled old8*old9 cannot vanish
  A.inv(A.rem(det)); // includes the denominator-free singular alternative
  const sigma=M.div(A.rem(un),A.rem(det)),pi=M.div(A.rem(vn),A.rem(det)),S=A.t;
  const B=quad(A,pi,M.N(sigma)), T=ops(B);
  const b=x=>B.lift(A.lift(x)), S2=B.lift(S), Z=B.t,Y=T.sub(B.lift(sigma),Z);
  const X=T.x, F1=T.factor(T.o), F2=T.factor(T.C(2)), FS=T.factor(S2);
  const BS=T.pMul(X,F1,F2,FS), PS=pn.map(b);
  const plus=T.sum, mi=T.sub, pr=T.mul;
  const [s1,z1,y1,zS,yS,zy]=[mi(S2,T.o),mi(Z,T.o),mi(Y,T.o),mi(Z,S2),mi(Y,S2),mi(Z,Y)];
  const [BZ,BY,PZ,PY,PSS]=[T.pEv(BS,Z),T.pEv(BS,Y),T.pEv(PS,Z),T.pEv(PS,Y),T.pEv(PS,S2)];
  const w0=[0,0,0,-20,15,-3].map(x=>T.rat(T.C(x),12)),
        w1=[14,-3,-3].map(x=>T.rat(T.C(x),12));
  const wi=(r,prv)=>plus(T.pEv(w0,r),pr(T.pEv(w1,r),prv));
  const JB=(f,z)=>plus(...f.map((r,j)=>T.rat(pr(r,T.pw(z,j+1)),j+1)));
  const wHull=plus(T.sc(JB(BS,Z),5),
       pr(plus(T.pw(Z,2),Z,T.N(T.rat(T.C(19),3)),
       T.N(T.rat(T.sc(pr(plus(S2,T.C(3)),mi(Z,T.C(2))),5),4))),PZ));
  const D8=mi(wHull,wi(Z,PZ));
  const lDen=pr(s1,z1,zS,PSS,PZ);
  const lNum=pr(y1,plus(pr(zy,wi(S2,PSS),z1,PZ),pr(yS,wHull,s1,PSS)));
  const D9N=mi(pr(PY,lNum),pr(wi(Y,PY),lDen));
  const d1=B.lift(A.rem(D1)),d2=B.lift(A.rem(D2));
  const G=U.pMul(U.pPow(U.x,2),U.pPow(U.factor(U.C(2)),2));
  const M2=b(js(U.pMul(U.pSub(U.pc(E),U.x),G),E));
  const W=plus(pr(mi(d2,pr(Y,d1)),D8,BY,lDen),
     T.N(pr(mi(d2,pr(Z,d1)),D9N,BZ)),T.N(T.rat(T.sc(pr(M2,zy,BZ,BY,lDen),5),4)));
  const norm=T.norm(W);
  const g1=gcd(f0,f1),g2=gcd(g1,norm);
  ck(g2.length===1 && g2[0]===1,"nonunit final ideal "+[p,a,e]);
  ck(norm.length===7,"quadratic norm check");
  out.push([f0[7],f1[7],norm[6]]);
 }
 ck(out.length===20,"orientation count");
 return out[0].map((_,i)=>out.reduce((r,v)=>F.mul(r,v[i]),1));
}
const expected={787:[596,596,141],1373:[836,836,464]};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=verify(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 rank-fourteen algebras, full joint ideal:",checks.join(" "));
}
