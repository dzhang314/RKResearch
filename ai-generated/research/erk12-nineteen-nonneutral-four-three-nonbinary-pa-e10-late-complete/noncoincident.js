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
    const kk=sites.map((y,i)=>M.div(pEv(baseT,y),w[i]));
    ck(kk.every(v=>v!==0),"nonzero K coefficients");
    const zero=()=>new Map(),key=(a,b)=>a*64+b, recover=k=>[Math.floor(k/64),k%64],
          mono=(a,b,c)=>c===0?zero():new Map([[key(a,b),c]]),
          add=(a,b)=>{const r=new Map(a);for(const [k,y] of b){
             const z=F.add(r.get(k)??0,y);if(z)r.set(k,z);else r.delete(k);
          }return r;},
          sc=(a,k)=>k===0?zero():new Map([...a].map(([b,v])=>[b,mul(k,v)]));
    const bi=(a,b)=>{let r=zero();for(const [id,x] of a)for(const [jd,y] of b){
      const k=id+jd,z=F.add(r.get(k)??0,mul(x,y));if(z)r.set(k,z);else r.delete(k);
    }return r;};
    const bsum=(...ls)=>ls.reduce(add,zero()), bmul=(...ls)=>ls.reduce(bi,mono(0,0,1));

    const p0=mono(0,0,1), p1=mono(1,0,1), p2=mono(0,1,1);
    const pa=[p0,p1,p2,bsum(...[p0,p1,p2].map((f,j)=>sc(f,M.div(M.N(kk[j]),kk[3]))))];
    const mt=TV.map(row=>bsum(...pa.map((x,i)=>sc(x,row[i]))));
    const lk=q=>[q.get(key(0,0))??0,q.get(key(1,0))??0,q.get(key(0,1))??0];
    for(let i=0;i<4;i++){
       const a=lk(pa[i]),b=lk(mt[i]);
       const pt=[0,1,2].map(j=>sub(mul(a[(j+1)%3],b[(j+2)%3]),mul(a[(j+2)%3],b[(j+1)%3])));
       const read=q=>M.sum(...lk(q).map((r,j)=>mul(r,pt[j])));
       ck(read(pa[i])===0&&read(mt[i])===0&&pa.every((r,j)=>j===i||read(r)!==0),"single-line boundary guard");
    }
    const psub=(a,b)=>add(a,sc(b,-1));
    const L=psub(bi(mt[1],pa[0]),bi(mt[0],pa[1]));
    const N=psub(sc(bi(mt[1],pa[0]),sites[0]),sc(bi(mt[0],pa[1]),sites[1]));
    const nu=sites.map((_,i)=>bmul(mt[i],...pa.filter((_,j)=>i!==j)));
    const colsT=[2,3].map(j=>bsum(sc(nu[0],sub(sites[1],sites[j])),sc(nu[1],sub(sites[j],sites[0])),sc(nu[j],sub(sites[0],sites[1]))));

    const HF=pMul(pPow(x,2),pPow(factor(e),2)), BF=[0,1,2,3].map(j=>pMul(HF,pPow(x,j)));
    const DF=sites.map(y=>BF.map(g=>pEv(dp(g),y))), dF=M.det(DF);
    ck(dF!==0,"F derivative determinant");
    const FF=sites.map((_,j)=>{
       const cof=sites.map((_,k)=>M.div(M.det(DF.map((r,i)=>r.map((v,l)=>l===k?(i===j?1:0):v))),dF));
       return pSum(...BF.map((g,k)=>pScale(g,cof[k])));
    });
    const FFv=FF.map(g=>sites.map(y=>pEv(g,y)));
    const rden=pa.map((_,j)=>bmul(...pa.filter((_,k)=>k!==j)));
    const fcard=sites.map((_,i)=>M.interp(sites,sites.map((_,j)=>i===j?1:0)));
    const fp=[0,1,2].map(n=>{
       const vals=sites.map((_,i)=>bmul(pa[i],bsum(...rden.map((r,j)=>sc(r,M.mul(M.div(w[j],w[i]),FFv[j][i],M.pw(sites[j],n)))))));
       return [0,1,2,3].map(k=>bsum(...vals.map((r,i)=>sc(r,fcard[i][k]??0))));
    });
    const f1=fp[1].map((p,j)=>psub(bi(L,p),bi(N,fp[0][j])));
    const f2=fp[2].map((p,j)=>psub(bi(L,p),bi(N,fp[1][j])));
    const L2=bi(L,L),N2=bi(N,N),LN=bi(L,N);
    const syn=R=>[bsum(bi(L2,R[1]),bi(LN,R[2]),bi(N2,R[3])),bsum(bi(L2,R[2]),bi(LN,R[3])),bi(L2,R[3])];
    const [aa,bb]=[syn(f1),syn(f2)];
    const dxy=(i,j)=>psub(bi(aa[i],bb[j]),bi(aa[j],bb[i]));
    const d20=dxy(2,0),gate=psub(bi(d20,d20),bi(dxy(2,1),dxy(1,0)));
    const mkeys=d=>Array.from({length:d+1},(_,j)=>Array.from({length:d-j+1},(_,k)=>key(j,k))).flat();
    function noInfinity(b,c){
       const PP=colsT.map(q=>{
          let a=[];
          for(const [n,v] of q){
             const [i,j]=recover(n);
             a=pSum(a,pScale(pMul(pPow([F.neg(b),F.neg(c)],4-i-j),pPow(x,j)),v));
          }
          return a;
       });
       return PP.every(r=>r.length===5)&&M.resultant(...PP,4,4)!==0;
    }
    let lc=null;
    loop:for(const b of [0,1,2,3,5,7])for(const c of [0,1,2,3,5,7]){
       if(noInfinity(b,c)){lc=[b,c];break loop;}
    }
    ck(lc!==null,"no quotient chart "+[p,a,e]);
    const line=bsum(p0,sc(p1,lc[0]),sc(p2,lc[1])), lm=mkeys(7),lm6=mkeys(6);
    const cols=d=>colsT.flatMap(q=>mkeys(d-4).map(k=>bi(q,new Map([[k,1]]))));
    function spanAdder(keys){
       const piv=Array(keys.length).fill(null), coord=Array(4096).fill(-1);
       keys.forEach((m,k)=>{coord[m]=k;});
       const ad=q=>{
          const r=Array(keys.length).fill(0);
          for(const [k,v] of q)r[coord[k]]=v;
          for(let i=0;i<keys.length;i++)if(r[i]){
             if(piv[i]===null){const a=F.inv(r[i]);for(let j=i;j<keys.length;j++)r[j]=mul(r[j],a);piv[i]=r;return true;}
             for(let j=i+1,t=r[i];j<keys.length;j++)r[j]=sub(r[j],mul(t,piv[i][j]));
          }
          return false;
       };
       return ad;
    }
    const span=spanAdder(lm6);
    for(const q of cols(6))ck(span(q),"quartic relation rank through6");
    const bas=lm6.map(k=>new Map([[k,1]])).filter(span);
    ck(bas.length===16,"quotient basis");
    const cols7=[...cols(7),...bas.map(q=>bi(q,line))],n=lm.length;
    ck(n===36&&cols7.length===36,"degree 7 size");
    const MM=lm.map((k,i)=>[...cols7.map(q=>q.get(k)??0),...lm.map((_,j)=>i===j?1:0)]);
    for(let i=0;i<n;i++){
       const j=MM.findIndex((r,k)=>k>=i&&r[i]!==0);ck(j>=i,"transport determinant");
       [MM[i],MM[j]]=[MM[j],MM[i]]; const t=F.inv(MM[i][i]);
       for(let k=i;k<2*n;k++)MM[i][k]=mul(MM[i][k],t);
       for(let j=0;j<n;j++)if(j!==i&&MM[j][i]){
          const t=MM[j][i]; for(let k=i;k<2*n;k++)MM[j][k]=sub(MM[j][k],mul(t,MM[i][k]));
       }
    }
    function qc(x){
       const src=lm.map(k=>x.get(k)??0);
       return MM.slice(20).map(r=>r.slice(n).reduce((u,v,k)=>F.add(u,mul(v,src[k])),0));
    }
    const colOps=[p0,p1,p2].map(t=>bas.map(r=>qc(bi(t,r))));
    function app(j,v){
       const T=colOps[j];
       let out=Array(16).fill(0);
       v.forEach((r,i)=>{if(r)for(let k=0;k<16;k++)out[k]=F.add(out[k],mul(T[i][k],r));});
       return out;
    }
    let unit=mono(0,0,1);
    for(let j=0;j<7;j++)unit=bi(unit,line);

    const un=qc(unit);
    function evalh(gate,d){
       const ad=[un];
       for(let j=1;j<=d;j++)ad.push(app(0,ad[j-1]));
       const reduce=(v,w,c)=>v.map((r,j)=>F.add(r,mul(w[j],c)));
       let gv=Array(16).fill(0);
       for(let i=d;i>=0;i--){
         let vi=Array(16).fill(0);
         for(let j=d-i;j>=0;j--)vi=reduce(app(2,vi),ad[d-i-j],gate.get(key(i,j))??0);
         gv=reduce(app(1,gv),vi,1);
       }
       return gv;
    }
    function makeAlgebra(v){
     return bas.map(r=>{
       const [i,j]=recover([...r.keys()][0]);
       let t=v;
       for(let h=0;h<6-i-j;h++)t=app(0,t);
       for(let h=0;h<i;h++)t=app(1,t);
       for(let h=0;h<j;h++)t=app(2,t);
       return t;
     });
    }
    const vg=evalh(gate,40), mg=makeAlgebra(vg);
    function rankQ(mat){
      const adder=spanAdder(Array.from({length:16},(_,i)=>i));
      return mat.filter(v=>adder(new Map(v.map((z,j)=>[j,z]).filter(([j,z])=>z)))).length;
    }
    const grow=rankQ(mg);
    ck(grow===6,"C-cut quotient rank "+[p,a,e,grow]);
    out.push(grow);


 }
 ck(out.length===20,"orientation count");
 console.log(p, "20 fixed orientations; C-cut generator multiplication rank", Math.min(...out), "of 16");
}
for(const p of [491,787,1373]) audit(p);
