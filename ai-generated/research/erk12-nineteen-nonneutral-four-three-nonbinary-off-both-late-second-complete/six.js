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




function audit(p){
 const F=field(p),M=ops(F),{C,sub,mul,pSub,pMul,pPow,pScale,pSum,pEv,pc,x,factor,pNeg}=M;
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>pEv([-1,20,-120,300,-330,132].map(C),i)===0);
 ck(roots.length===5,"five fixed simple split roots");
 const J=[M.z,...[0,-1,20,-120,300,-330,132].map((v,j)=>M.rat(C(v),j+1))];
 const Ipoly=a=>[M.z,...a.map((v,j)=>M.rat(v,j+1))];
 const dp=a=>a.slice(1).map((c,j)=>M.sc(c,j+1));
 const out=[];
 for(const a of roots)for(const e of roots)if(a!==e){
    const bs=roots.filter(b=>b!==a&&b!==e),sites=[...bs,a];
    const P=pMul(...bs.map(factor)),model=pMul(P,x,factor(e),factor(1)),IM=Ipoly(model);
    const H=pSub(pScale(IM,pEv(J,e)),pScale(J,pEv(IM,e))),q=sites.map(x=>pEv(H,x));
    const hp=pMul(pPow(x,2),pPow(factor(e),2)),basis=[0,1,2,3].map(d=>pMul(hp,pPow(x,d)));
    const mt=sites.map(y=>basis.map(g=>pEv(dp(g),y))),de=M.det(mt);
    ck(de!==0&&q.every(z=>z!==0)&&pEv(J,e)!==0,"fixed evaluation guard");
    function solve(rhs){
      const sl=sites.map((_,j)=>M.div(M.det(mt.map((r,i)=>r.map((v,k)=>k===j?rhs[i]:v))),de));
      return pSum(...basis.map((g,j)=>pScale(g,sl[j])));
    }
    const Cpoly=pMul(P,pPow(x,2),pPow(factor(e),2));
    const hh=bs.map(b=>M.div(pEv(H,b),pEv(dp(Cpoly),b)));
    const col3=M.sum(M.mul(hh[0],sub(bs[1],bs[2])),M.mul(hh[1],sub(bs[2],bs[0])),M.mul(hh[2],sub(bs[0],bs[1])));
    const R=solve(q),Rr=sites.map((y,i)=>M.div(pEv(R,y),q[i]));
    const getcol=(rs,k)=>pSum(pScale(rs[0],sub(sites[1],sites[k])),
          pScale(rs[1],sub(sites[k],sites[0])),pScale(rs[k],sub(sites[0],sites[1])));
    const gcon=[getcol(Rr.map(pc),2)[0]??0,getcol(Rr.map(pc),3)[0]??0];
    const Tk=[];
    sites.forEach((_,i)=>{
          const cr=solve(q.map((z,j)=>j===i?z:0));
          const params=pMul(...sites.filter((_,j)=>i!==j).map(u=>pNeg(factor(u))));
          cr.forEach((v,j)=>{Tk[j]=pSum(Tk[j]??[],pScale(params,v));});
    });
    const ratios=sites.map((y,i)=>pScale(pMul(pNeg(factor(y)),pSum(...Tk.map((P,j)=>pScale(P,M.pw(y,j))))),M.I(q[i])));
    const ca=getcol(ratios,2), cb=getcol(ratios,3);
    ck(ca.length===5&&cb.length===5,"affine polynomial degree drop");
    const ta=M.pDivExact(ca,M.factor(a)),tb=M.pDivExact(cb,M.factor(a));
    ck(ta.length===4&&tb.length===4,"cubic degrees");
    const res=M.resultant(ta,tb,3,3);
    const row=[pEv(J,e),...q,de,...gcon,ta[3],tb[3],res];
    ck(row.every(t=>t!==0)&&col3!==0,"some actual gate vanished "+[p,a,e,row,col3]);
    out.push([...row,col3]);
 }
 ck(out.length===20,"fixed orientation count");
 return out[0].map((_,j)=>out.reduce((v,r)=>F.mul(v,r[j]),1));
}
for(const p of [491,787,1373]) console.log(p,audit(p));
