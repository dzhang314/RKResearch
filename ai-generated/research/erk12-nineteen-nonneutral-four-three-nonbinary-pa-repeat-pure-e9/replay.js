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
    const F=field(p), R=ops(F);
    const {C,sum,mul,sub,div,pEv,pMul,pPow,pc,pSub,pScale,pDivExact,
           factor,pSum,x}=R;
    const d5=[-1,20,-120,300,-330,132].map(C);
    const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv(d5,i)===0);
    ck(roots.length===5,"fixed roots not split");
    const rows=[];
    for (const a of roots) for (const e of roots) if (a!==e) {
        const t=div(a,C(2)), E=div(e,t);
        ck(E!==0&&E!==1&&E!==2,"fixed half-clock guard");
        const P=pMul(...roots.filter(z=>z!==a&&z!==e).map(z=>[F.neg(z),t]));
        const pn=pScale(P,F.inv(pEv(P,C(1)))), p0=pn[0];
        ck(F.add(pEv(pn,C(2)),C(4))!==0,"physical-four model guard");
        const H=pMul(pPow(x,2),pSub(pc(C(2)),x));
        const Q=pDivExact(pSub(pn,H),factor(C(1)));
        ck(Q.length===3,"harmonic leader");
        const int=f=>sum(...f.map((c,j)=>div(mul(c,R.pw(E,j+1)),C(j+1))));
        const lin=f=>[int(pMul(x,f)),F.neg(int(f))]; // integral of (X−S) f(X)
        const G=pMul(pPow(x,2),pPow(pSub(x,pc(C(2))),2));
        const M0=int(G), M1=int(pMul(x,G));
        const A=int(pMul(pSub(x,pc(C(2))),pn));
        const Lambda=int(pMul(x,pSub(x,pc(C(2))),pn));
        const F2=pMul(factor(C(1)),factor(C(2)));
        const If=lin(F2), D=lin(pMul(x,F2)), N=lin(pMul(pPow(x,2),F2));
        const QQ=pSum(If,[div(Lambda,p0),F.neg(div(A,p0))]);
        const origin=pSub(pMul(D,D),pMul(N,QQ));
        const dn=F.add(F.mul(D[0],N[1]),F.neg(F.mul(D[1],N[0])));
        const originChecks=[p0,Lambda,origin[2],pEv(origin,E),dn];

        const F2h=quad(F,div(Q[0],Q[2]),div(Q[1],Q[2]));
        const S=F2h.t, U=ops(F2h), eu=F2h.lift(E), lu=F2h.lift(Lambda);
        const outer=U.sum(F2h.lift(M0),U.div(lu,S));
        const Z=U.div(U.sum(F2h.lift(M1),lu),outer);
        const hull=U.pMul(U.x,U.factor(U.o),U.factor(U.C(2)),U.factor(S),U.factor(Z));
        const gate=U.sum(...hull.map((c,j)=>U.rat(U.mul(c,U.pw(eu,j+1)),j+1)));
        const harmonicChecks=[S,lu,outer,gate].map(U.norm);
        const checks=[...originChecks,...harmonicChecks];
        ck(checks.every(x=>x!==0),"vanishing guard "+[p,a,e,checks]);
        rows.push(checks);
    }
    ck(rows.length===20,"orientation count");
    return rows[0].map((_,i)=>rows.reduce((r,s)=>F.mul(r,s[i]),1));
}
const expected={
    787:[72,103,95,632,25,379,378,501,299],
    1373:[732,1319,483,353,1096,185,170,1067,1106]
};
for(const key of Object.keys(expected)){
    const p=Number(key), checks=audit(p);
    ck(checks.join(",")===expected[p].join(","),"checksum");
    console.log(p,"20 orientations, origin and harmonic gates:",checks.join(" "));
}
