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
    function detFast(rows) {
        const n=rows.length, d=Array(1<<n).fill(z),pc=Array(1<<n).fill(0);
        d[0]=o;
        for(let mask=1;mask<(1<<n);mask++)pc[mask]=pc[mask>>1]+(mask&1);
        for(let mask=0;mask<(1<<n)-1;mask++) {
            for(let j=0;j<n;j++) if(!(mask&(1<<j))) {
                const v=M(rows[pc[mask]][j],d[mask]), dest=mask|(1<<j);
                d[dest]=A(d[dest],pc[mask>>(j+1)]%2?N(v):v);
            }
        }
        return d.at(-1);
    }
    function resultant(f,g,m,n){
        ck(f.length===m+1&&g.length===n+1,"degree drop");
        return detFast(Array.from({length:m+n},(_,j)=>Array.from({length:m+n},(_,k)=>{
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





function ninth(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const ip=r=>[0,...r.map((v,j)=>M.rat(v,j+1))];
 const nodes=[0,1,2].map(C), out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
   const bs=roots.filter(b=>b!==a&&b!==e),P=pMul(...bs.map(factor)),P0=P[0];
   const J=t=>pMul(x,factor(t),factor(M.sc(t,2)),factor(a));
   const h0=t=>pEv(ip(J(t)),e),q=t=>pEv(ip(pMul(J(t),factor(e))),e);
   const h1=t=>sub(mul(P0,pEv(ip(pMul(factor(t),factor(M.sc(t,2)),factor(a),factor(e))),e)),
         M.mul(t,e,pEv(ip(pMul(factor(a),factor(M.sc(t,2)),P)),e)));
   const qs=[q,h0,h1].map(f=>M.interp(nodes,nodes.map(f)));
   ck(qs.every(h=>h.length===3),"true quadratic leaders");
   const R0=M.resultant(qs[0],qs[1],2,2),R1=M.resultant(qs[0],qs[2],2,2);
   const row=[P0,...qs.map(h=>h[2]),R0,R1];
   ck(row.every(v=>v!==0),"ninth resultant "+[p,a,e,row]);
   out.push(row);
 }
 ck(out.length===20,"orientation count");
 return out[0].map((_,j)=>out.reduce((z,r)=>F.mul(z,r[j]),1));
}

function firstStopA(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const dp=a=>a.slice(1).map((c,j)=>M.sc(c,j+1));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
    const bs=roots.filter(b=>b!==a&&b!==e),sites=[...bs,a];


    const baseT=pMul(pPow(x,2),factor(e)),basis=[0,1,2,3].map(j=>pMul(baseT,pPow(x,j)));
    const mat=sites.map(y=>basis.map(g=>pEv(dp(g),y))),det0=M.det(mat);
    ck(det0!==0,"T derivative determinant");
    const TT=sites.map((_,j)=> {
       const sol=sites.map((_,l)=>M.div(M.det(mat.map((r,i)=>r.map((v,k)=>k===l?(i===j?1:0):v))),det0));
       return pSum(...basis.map((g,l)=>pScale(g,sol[l])));
    });
    const TV=TT.map(g=>sites.map(y=>pEv(g,y)));
    const w=sites.map((y,i)=>M.I(M.mul(...sites.filter((_,j)=>i!==j).map(v=>sub(y,v)))));

    const HF=pMul(pPow(x,2),pPow(factor(e),2)), BF=[0,1,2,3].map(j=>pMul(HF,pPow(x,j)));
    const DF=sites.map(y=>BF.map(g=>pEv(dp(g),y))), dF=M.det(DF);
    ck(dF!==0,"F derivative determinant");
    const FF=sites.map((_,j)=>{
       const cof=sites.map((_,k)=>M.div(M.det(DF.map((r,i)=>r.map((v,l)=>l===k?(i===j?1:0):v))),dF));
       return pSum(...BF.map((g,k)=>pScale(g,cof[k])));
    });
    const FFv=FF.map(g=>sites.map(y=>pEv(g,y)));

    const pv=FFv.map(row=>row[3]);
    ck(pv.every(x=>x!==0),"known a row guard");
    const sk=w.map((v,j)=>M.div(v,pv[j]));
    const read=[0,1].map(n=>M.sum(...pv.map((v,i)=>M.mul(v,M.sum(...sk.map((s,j)=>M.mul(s,TV[j][i],M.pw(sites[j],n))))))));
    const row=[dF,det0,...pv,...read];
    ck(row.every(x=>x!==0),"fixed a evaluation gate "+[p,a,e,row]);
    out.push(row);
 }
 ck(out.length===20,"orientation count");
 return out[0].map((_,j)=>out.reduce((z,r)=>F.mul(z,r[j]),1));
}

function seven(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const J=[M.z,...[0,-1,20,-120,300,-330,132].map((v,j)=>M.rat(C(v),j+1))];
 const Ipoly=a=>[M.z,...a.map((v,j)=>M.rat(v,j+1))];
 const dp=a=>a.slice(1).map((c,j)=>M.sc(c,j+1));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
    const bs=roots.filter(b=>b!==a&&b!==e),sites=[...bs,a];
    const P=pMul(...bs.map(factor)),model=pMul(P,x,factor(a),factor(1)),IM=Ipoly(model);
    const H=pSub(pScale(IM,pEv(J,e)),pScale(J,pEv(IM,e))),q=sites.map(x=>pEv(H,x));

    const Ma=pMul(P,x,factor(e),factor(1)),Ia=Ipoly(Ma);
    const Ha=pSub(pScale(Ia,pEv(J,e)),pScale(J,pEv(Ia,e)));
    const hs=bs.map(x=>pEv(Ha,x));
    const dets=[sub(mul(q[0],hs[1]),mul(q[1],hs[0])),sub(mul(q[0],hs[2]),mul(q[2],hs[0])),sub(mul(q[1],hs[2]),mul(q[2],hs[1]))];
    ck(dets.every(x=>x!==0),"two source fixed minors "+[p,a,e,dets]);
    out.push(dets);
 }
 ck(out.length===20,"orient");
 return out[0].map((_,j)=>out.reduce((r,a)=>F.mul(r,a[j]),1));
}


const expect={
  787:[[275,476,354,24,650,226],[607,10,767,362,362,302,282,240],[567,291,73]],
  1373:[[170,58,902,271,619,476],[1242,482,688,961,63,932,1321,639]],
};
for (const prime of [787,1373]) {
    const got=[ninth(prime),firstStopA(prime)];
    if(prime===787)got.push(seven(prime));
    ck(JSON.stringify(got)===JSON.stringify(expect[prime]),"checksum");
    console.log(prime,"ninth and fixed-a gates",got[0].join(" "),got[1].join(" "));
    if(prime===787) console.log(prime,"seven-clean source minors",got[2].join(" "));
}
const extra=seven(491);
ck(extra.join(",")==="82,9,281","checksum");
console.log(491,"seven-clean source minors",extra.join(" "));
