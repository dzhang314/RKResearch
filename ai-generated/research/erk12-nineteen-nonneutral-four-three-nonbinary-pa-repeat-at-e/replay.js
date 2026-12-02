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


function audit(p) {
 const F=field(p), U=ops(F);
 const {C,sum,mul,sub,div,pEv,pMul,pPow,pc,pSub,pScale,pSum,cn,x}=U;
 const d5=[-1,20,-120,300,-330,132].map(C);
 const roots=Array.from({length:p},(_,i)=>pEv(d5,i)===0?i:null).filter(i=>i!==null);
 ck(roots.length===5,"fixed roots not split");
 const rows=[];
 for (const a of roots) for (const e of roots) if(a!==e) {
   const t=div(a,C(2)), E=div(e,t), S=E, A=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const f2=[0,...d5.map((d,i)=>mul(d,U.pw(t,i+1)))];
   const js=(f,z)=>sum(...f.map((r,j)=>div(mul(r,U.pw(z,j+1)),C(j+1))));
   const jE=js(f2,E),jA=js(f2,A);
   const pf=f=>sub(mul(jE,js(f,A)),mul(jA,js(f,E)));
   const cc=q=>pf(pMul(x,U.factor(A),U.factor(E),q));
   const [m0,m1,m2,m3]=Array.from({length:4},(_,j)=>cc(pPow(x,j)));
   const P=pMul(...roots.filter(z=>z!==a&&z!==e).map(z=>[F.neg(z),t]));
   const pn=pScale(P,F.inv(pEv(P,C(1))));
   const J=js(pMul(U.factor(A),pn),E), L=js(pMul(x,U.factor(A),pn),E);
   const f3=pMul(U.factor(C(1)),U.factor(A),U.factor(S));
   const n1=js(pMul(x,f3),E),n2=js(pMul(x,x,f3),E);
   const r0=sum(js(f3,E),div(sub(L,mul(S,J)),pn[0]));
   const mat=[[F.neg(n1),r0],[sub(m1,m2),sub(m1,m0)]];
   const rhs=[F.neg(n2),sub(m2,m3)];
   const det=U.det(mat);
   const du=div(U.det([[rhs[0],mat[0][1]],[rhs[1],mat[1][1]]]),det);
   const dv=div(U.det([[mat[0][0],rhs[0]],[mat[1][0],rhs[1]]]),det);
   const D=[dv,F.neg(du),C(1)];
   const tau=div(cc(pMul(U.factor(E),D)),sub(C(1),E));
   const k0=cc(pMul(x,U.factor(C(1)),U.factor(E))),k1=cc(pMul(U.factor(C(1)),U.factor(E)));
   const [p0,p1,p2,p3]=pn;
   const pu=sub(p0,mul(sum(p2,mul(p3,du)),dv)),
       pv=sum(p1,mul(p2,du),mul(p3,sub(mul(du,du),dv)));
   const F0=sum(mul(k0,pu),mul(k1,sum(F.neg(mul(p0,du)),F.neg(mul(p1,dv)),mul(p3,dv,dv))),mul(tau,dv));
   const F1=sum(mul(k0,pv),mul(k1,pu),F.neg(mul(tau,sub(du,E))));
   const checks=[det,F0,pEv(pn,E),L];
   rows.push(checks);
   ck(checks.every(v=>v!==0),"vanishing exact guard "+[p,a,e]);
 }
 ck(rows.length===20,"orientation count");
 return rows[0].map((_,i)=>rows.reduce((r,v)=>F.mul(r,v[i]),1));
}
const expected={491:[244,208,17,71],1373:[676,905,76,1319]};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 repeated-e cubatures:",checks.join(" "));
}
