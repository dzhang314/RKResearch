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
const opcache=new WeakMap();
function ops(F) {
    if(opcache.has(F))return opcache.get(F);
    const {add:A,mul:M,neg:N,inv:I,z,o}=F;
    const prev=F.base?ops(F.base):null;
    const C=n=>prev?F.lift(prev.C(n)):F.lift(n);
    const sum=(...a)=>a.reduce(A,z), mul=(...a)=>a.reduce(M,o);
    const sub=(a,b)=>A(a,N(b)), sc=(a,n)=>M(a,C(n)), rat=(a,n)=>M(a,I(C(n)));
    const div=(a,b)=>M(a,I(b)), pw=(a,n)=>mul(...Array(n).fill(a));
    const zero=a=>prev? a.every(prev.zero):a===0;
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
            if(zero(b))return z;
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
    const O={C,sum,mul,sub,sc,rat,div,pw,zero,norm,z,o,A,M,N,I,
        tr,pSum,pScale,pNeg,pSub,pMul,pPow,pRat,pSc,pEv,pc,x,cn,factor,pDivExact,det,resultant,interp};
    opcache.set(F,O);
    return O;
}

function adjoin(E,f) {
    const {add:A,mul:M,neg:N,z,o}=E;
    const n=f.length-1, basis=j=>Array.from({length:n},(_,i)=>i===j?o:z);
    function add(a,b){return a.map((c,j)=>A(c,b[j]));}
    function neg(a){return a.map(N);}
    function mul(a,b){
        const c=Array(2*n-1).fill(z);
        a.forEach((x,i)=>b.forEach((y,j)=>{c[i+j]=A(c[i+j],M(x,y));}));
        for(let i=2*n-2;i>=n;i--)for(let j=0;j<n;j++) c[i-n+j]=A(c[i-n+j],N(M(c[i],f[j])));
        return c.slice(0,n);
    }
    function det(rows){
        if(!rows.length)return o;
        return rows[0].reduce((r,v,j)=>{
            const g=M(v,det(rows.slice(1).map(row=>row.filter((_,k)=>k!==j))));
            return A(r,j%2?N(g):g);
        },z);
    }
    function mat(a){
        const cols=Array.from({length:n},(_,j)=>mul(a,basis(j)));
        return Array.from({length:n},(_,i)=>cols.map(c=>c[i]));
    }
    function inv(a){
        const m=mat(a), d=E.inv(det(m));
        return Array.from({length:n},(_,j)=>M(det(m.map((r,i)=>r.map((x,k)=>j===k?i===0?o:z:x))),d));
    }
    return {lift:x=>[x,...Array(n-1).fill(z)],z:Array(n).fill(z),o:basis(0),
         t:basis(1),add,mul,neg,inv,norm:x=>E.norm(det(mat(x))),base:E};
}

function setup(F,alpha,s,m,others,pn,eps) {
    const O=ops(F); const {C,sum,mul,sub,sc,rat,div,pw,zero,norm,z,o,A,M,N,
                     pSum,pScale,pNeg,pSub,pMul,pPow,pRat,pSc,pEv,pc,x,cn,factor,pDivExact,interp}=O;
    const H=pMul(pPow(x,2),pSub(cn(2),x));
    const W0=pSum(pRat(pSc(pPow(x,5),-1),4),pRat(pSc(pPow(x,4),5),4),pRat(pSc(pPow(x,3),-5),3));
    const W1=pRat(pSum(cn(14),pSc(pPow(x,2),-3),pSc(x,-3)),12);
    const Wh=pRat(pMul(pPow(x,2),pSub(x,cn(1)),pSub(pSc(x,3),cn(7))),3);
    const b3=pMul(factor(C(2)),others);
    const B=pMul(x,b3,factor(alpha));
    const DD=sum(m,sc(s,-2),C(4));
    const k=pEv(pn,C(2));
    ck(zero(sub(k,C(-4))),"actual model4 amplitude");
    const L0=pMul(pSub(cn(1),x),pSum(cn(1),pScale(pSum(x,pc(sub(C(2),s))),div(o,sc(DD,3)))));
    const L=pSub(L0,pScale(others,div(pEv(L0,C(2)),pEv(others,C(2)))));
    ck(zero(pEv(L,C(2))),"actual model4 W");
    const U=v=>pSum(W0,pMul(pSub(W1,L),v));
    const um=U(pn);
    const T2=pDivExact(um,b3);
    const forms=v=>{
        const m1=pRat(pSub(pPow(x,2),v),2),m2=pRat(pSub(pPow(x,3),v),3);
        const m3=pRat(pSum(pPow(x,4),pMul(pSub(x,cn(2)),v)),4);
        const m4=pRat(pSum(pPow(x,5),pMul(pSub(pSum(pPow(x,2),x,cn(-3)),L),v)),5);
        const m5=pNeg(pSum(...[m1,m2,m3,m4].map((mi,j)=>pScale(mi,B[j+1]))));
        const av=pMul(pSub(cn(1),x),v);
        return [pSum(pSc(av,4),pNeg(m5),pSc(m4,2),pSc(m3,4),pSc(m2,-8)),
                pSum(m4,pRat(pSc(m3,-11),3),pSc(m2,3),pRat(pNeg(av),3))];
    };
    const raw=forms(pn), f0=forms([]), f1=forms([o]).map((v,i)=>pSub(v,f0[i]));
    const at=(X,v)=>f0.map((r,j)=>sum(pEv(r,X),mul(v,pEv(f1[j],X))));
    const uAt=(X,v)=>sum(pEv(W0,X),mul(v,pEv(pSub(W1,L),X)));
    const va=pEv(H,alpha), pa=pEv(pn,alpha), ua=uAt(alpha,va);
    const qv=v=>mul(v,sub(v,pa));
    const mass=div(ua,qv(va)), vstar=div(N(pEv(W0,alpha)),mul(mass,va));
    ck(zero(sub(uAt(alpha,vstar),mul(mass,qv(vstar)))),"second amplitude identity");
    const cv=rat(sum(s,o),5), cw=rat(C(-1),5);
    const K=adjoin(F,b3);
    const inK=f=>f.reduceRight((w,v)=>K.add(K.mul(w,K.t),K.lift(v)),K.z);
    const inv=K.inv(inK(pn));
    const low=raw.map(g=>O.tr(K.mul(inK(g),inv)));
    const heads=(Z,vals)=>low.map((l,j)=>pSum(l,pScale(b3,div(sub(vals[j],pEv(l,Z)),pEv(b3,Z)))));
    return {O,alpha,s,m,others,pn,eps,H,W0,W1,Wh,b3,B,k,L,um,T2,raw,at,uAt,va,pa,ua,qv,mass,vstar,cv,cw,heads};
}
function gates(D,Z,v0,h,fresh) {
    const {alpha,pn,H,W0,W1,Wh,b3,B,um,raw,at,uAt,va,pa,ua,qv,mass,heads}=D;
    const {C,sum,mul,sub,sc,rat,div,pw,zero,norm,z,o,A,M,N,pSum,pScale,pNeg,pSub,pMul,pPow,pRat,pSc,pEv,pc,x,cn,factor,pDivExact,resultant}=D.O;
    const delta=sub(v0,pEv(H,Z));
    const da=rat(sc(mul(sub(Z,C(2)),delta),5),4);
    const ev=sub(mul(sub(pw(Z,2),C(4)),delta),pEv(B,Z));
    const ew=sum(pEv(W0,Z),mul(pEv(W1,Z),v0),N(pEv(Wh,Z)),rat(delta,3));
    const es=[ev,ew];
    const guard=fresh?pMul(b3,factor(Z)):b3;
    const res=raw.map((r,j)=>pDivExact(pSub(pScale(pSub(r,pMul(pn,h[j])),da),pScale(um,es[j])),guard));
    const deg=fresh?2:3;
    const gcd=resultant(res[0],res[1],deg,deg);
    ck(res.every(f=>norm(f[deg])!==0), "fresh model leader nonunit");
    const miss=at(D.eps,z).map((g,j)=>sub(mul(da,g),mul(pEv(W0,D.eps),es[j])));
    let aGate=o;
    if(fresh) {
        const cjMinus=at(alpha,va).map((r,j)=>div(sub(mul(pEv(h[j],alpha),va),r),ua));
        const V=pMul(x,pSub(x,pc(pa)));
        const g0=at(alpha,z), g1=at(alpha,o).map((v,j)=>sub(v,g0[j]));
        const Uline=[pEv(W0,alpha),pEv(pSub(W1,D.L),alpha)];
        const ps=es.map((e,j)=>{
            const r=pSum(pc(g0[j]),pScale(x,sub(g1[j],pEv(h[j],alpha))),pScale(V,mul(cjMinus[j],mass)));
            const n=pSub(pScale(V,mass),Uline);
            return pDivExact(pSum(pScale(r,da),pScale(n,e)),factor(va));
        });
        aGate=resultant(ps[0],ps[1],1,1);
        ck(ps.every(f=>norm(f[1])!==0),"a repeat leader nonunit");
    }
    const norms=[da,gcd,...miss,aGate].map(norm);
    ck(norms.every(v=>v!==0),"gate zero ["+fresh+","+norms+"]");
    return norms;
}


function audit(p,mode) {
    const E0=field(p), P=ops(E0);
    const {C,N,div,pEv,pMul,pScale,pc,x,pSub,pPow,sc,factor}=P;
    const d5=[-1,20,-120,300,-330,132].map(C);
    const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv(d5,i)===0);
    ck(roots.length===5,"not split");
    const rows=[], errs=[];
    for (const a of roots)for(const e of roots)if(a!==e) {
      try {
        const rest=roots.filter(z=>z!==a&&z!==e);
        let upper,a0,s0,m0,o0,pn0,ep0;
        if(mode==="third") {
            const t=a, eps=div(e,t), tP=pMul(...rest.map(r=>[N(r),t]));
            const pn=pScale(tP,div(C(-4),pEv(tP,C(2))));
            const G=pSub(pn,pMul(pPow(x,2),pSub(pc(C(2)),x)));
            ck(G.length===4,"early harmonic polynomial degree loss");
            const mono=pScale(G,E0.inv(G[3]));
            const E1=adjoin(E0,mono), K=ops(E1), h=E1.t;
            const u=K.sum(E1.lift(mono[2]),h);
            const s=K.N(u), m=K.sum(E1.lift(mono[1]),K.mul(h,u));
            upper=E1; a0=E1.o; s0=s; m0=m; o0=[m,K.N(s),E1.o];
            pn0=pn.map(E1.lift); ep0=E1.lift(eps);
        } else {
            const W=pMul(...rest.map(factor));
            const f4=[sc(W[0],5),sc(W[1],6),sc(W[2],8),C(12)];
            const E1=adjoin(E0,pScale(f4,E0.inv(f4[3]))), K=ops(E1), t=E1.t;
            const alpha=K.div(E1.lift(a),t), eps=K.div(E1.lift(e),t);
            const tP=K.pMul(...rest.map(r=>[K.C(-r),t]));
            const pn=K.pScale(tP,K.I(K.pEv(tP,E1.o)));
            const Q=K.pDivExact(K.pSub(pn,K.pMul(K.pPow(K.x,2),K.pSub(K.cn(2),K.x))),K.factor(E1.o));
            ck(Q.length===3,"nonquadratic harmonic factor");
            const E2=quad(E1,K.div(Q[0],Q[2]),K.div(Q[1],Q[2])), U=ops(E2);
            upper=E2; a0=E2.lift(alpha); s0=U.sum(a0,E2.t); m0=U.mul(a0,E2.t);
            o0=U.pMul(U.factor(E2.o),U.factor(E2.t)); pn0=pn.map(E2.lift); ep0=E2.lift(eps);
        }
        const B1=setup(upper,a0,s0,m0,o0,pn0,ep0);
        const O=B1.O;
        const {va,vstar,ua,at,heads,alpha:A1,mass,qv}=B1;
        ck(B1.T2.length===3,"T2 degree loss");
        const us=O.mul(mass,qv(vstar));
        const det=O.sub(O.mul(va,us),O.mul(vstar,ua));
        const jA=at(A1,va), jS=at(A1,vstar);
        const hh=heads(A1,jA.map((u,j)=>O.div(O.sub(O.mul(u,us),O.mul(jS[j],ua)),det)));
        const same=gates(B1,A1,vstar,hh,false);
        const E2=quad(upper,O.div(B1.T2[0],B1.T2[2]),O.div(B1.T2[1],B1.T2[2]));
        const B2=setup(E2,E2.lift(a0),E2.lift(s0),E2.lift(m0),o0.map(E2.lift),B1.pn.map(E2.lift),E2.lift(B1.eps));
        const Q=B2.O,Z=E2.t,v0=Q.pEv(B2.pn,Z);
        ck(Q.zero(B2.uAt(Z,v0)),"bad T2 root");
        ck(Q.norm(v0)!==0&&Q.norm(Q.sub(Z,B2.alpha))!==0,"fresh special");
        const h2=B2.heads(Z,B2.at(Z,v0).map(u=>Q.div(u,v0)));
        const fresh=gates(B2,Z,v0,h2,true);
        rows.push([...same,...fresh]);
      }catch(e0){errs.push([a,e,e0.message]);}
    }
    return [rows.length,errs,rows.length?rows[0].map((_,j)=>rows.reduce((m,r)=>E0.mul(m,r[j]),1)):[]];
}

const expected={
  653:{third:[626,634,380,496,1,183,126,605,504,191],
       single:[239,453,155,246,1,199,486,576,17,251]},
  787:{third:[57,265,27,221,1,189,586,353,437,668],
       single:[576,147,352,67,1,467,556,288,88,687]}
};
for(const key of Object.keys(expected)){
    const p=Number(key);
    for(const mode of ["third","single"]){
        const [n,errors,products]=audit(p,mode);
        ck(n===20 && errors.length===0 && products.join(",")===expected[p][mode].join(","),
           "finite audit failed: "+JSON.stringify({p,mode,n,errors,products}));
        console.log(p,mode,"20 exact orientations:",products.join(" "));
    }
}
