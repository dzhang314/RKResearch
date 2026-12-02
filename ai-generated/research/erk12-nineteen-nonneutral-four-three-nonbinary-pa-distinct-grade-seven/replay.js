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
 function J(f) {return [C(0),...f.map((r,j)=>div(r,C(j+1)))];}
 const Jk=(f,k)=>k?Jk(J(f),k-1):f;
 const rows=[];
 for (const a of roots) for (const e of roots) if (a!==e) {
   const t=div(a,C(2)),E=div(e,t),A=C(2);
   ck(E!==0&&E!==1&&E!==2,"fixed clock guard");
   const f2=[C(0),...d5.map((d,i)=>mul(d,U.pw(t,i+1)))],JF=J(f2);
   const [jE,jA]=[pEv(JF,E),pEv(JF,A)];
   const I=(f,k,z)=>pEv(Jk(f,k),z);
   const PP=(f,k)=>sub(mul(jE,I(f,k,A)),mul(jA,I(f,k,E)));
   const G=pMul(pPow(x,2),pPow(pSub(x,cn(2)),2)),XG=pMul(x,G),X2G=pMul(x,XG);
   const [m0,m1,m2]=[I(G,1,E),I(XG,1,E),I(G,2,E)];
   const [p3,p2,p2x,p1,p1x,p1xx]=[PP(G,3),PP(G,2),PP(XG,2),PP(G,1),PP(XG,1),PP(X2G,1)];
   const Zden=sub(mul(p3,m0),mul(m2,p2));
   const Znum=sub(mul(p3,m1),mul(m2,p2x));
   const Z=div(Znum,Zden);
   const Uraw=pMul(U.factor(Z),U.factor(E),G), eqE=PP(Uraw,1);
   const GE=pEv(G,E);
   const common=mul(p3,sub(E,Z),GE);
   const Yden=sub(mul(m2,sub(p1x,mul(Z,p1))),common);
   const Ynum=sub(mul(m2,sub(p1xx,mul(Z,p1x))),mul(E,common));
   const Y=div(Ynum,Yden);
   const checks=[jE,jA,m2,p3,Zden,Z,sub(Z,C(1)),sub(Z,C(2)),sub(Z,E),eqE,Yden,
      Y,sub(Y,C(1)),sub(Y,C(2)),sub(Y,E),sub(Y,Z),sub(m1,mul(Z,m0))];
   rows.push(checks);
   ck(checks.every(r=>r!==0),"vanishing exact guard "+[p,a,e]);
 }
 ck(rows.length===20,"orientation count");
 return rows[0].map((_,i)=>rows.reduce((r,v)=>F.mul(r,v[i]),1));
}
const expected={
    491:[163,163,91,89,333,159,128,461,311,380,180,193,278,416,83,400,480],
    1373:[218,218,401,659,353,680,64,366,1095,648,599,378,612,987,1165,465,86]
};
for (const key of Object.keys(expected)) {
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 ordered failure pairs:",checks.join(" "));
}
