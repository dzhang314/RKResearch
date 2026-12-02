"use strict";

// Deterministic exact modular replay. All Number values are integers of
// size O(p^2) before reduction; p <= 787, well inside exact range.
// Quotient is the entire finite algebra F_p[t]/(monic g3), not a numerical root.

function check(ok, message) {
    if (!ok) throw new Error(message);
}

function arithmetic(p) {
    const mod = x => ((x % p) + p) % p;
    function binpow(x, n) {
        let a = mod(x), r = 1;
        while (n > 0) {
            if (n % 2) r = mod(r*a);
            a = mod(a*a);
            n = Math.floor(n/2);
        }
        return r;
    }
    function fi(x) {
        check(mod(x) !== 0, "zero scalar inverse");
        const r = binpow(x, p-2);
        check(mod(r*x) === 1, "invalid scalar inverse");
        return r;
    }
    function trim(poly) {
        const r = poly.map(mod);
        while (r.length && r[r.length-1] === 0) r.pop();
        return r;
    }
    function add(a,b) {
        return trim(Array.from({length:Math.max(a.length,b.length)}, (_,j)=>(a[j]||0)+(b[j]||0)));
    }
    const neg = a=>trim(a.map(x=>-x));
    const sub = (a,b)=>add(a,neg(b));
    function mul(a,b) {
        if (!a.length || !b.length) return [];
        const r=Array(a.length+b.length-1).fill(0);
        for (let i=0;i<a.length;i++) for (let j=0;j<b.length;j++) r[i+j]=mod(r[i+j]+a[i]*b[j]);
        return trim(r);
    }
    const scale=(a,c)=>trim(a.map(x=>x*c));
    function div(a,b) {
        check(b.length>0,"zero divisor polynomial");
        let r=a.slice(), q=[];
        const inv=fi(b[b.length-1]);
        while (r.length>=b.length) {
            const j=r.length-b.length, c=mod(r[r.length-1]*inv);
            q[j]=c;
            r=sub(r,[...Array(j).fill(0),...scale(b,c)]);
        }
        return [Array.from({length:q.length},(_,i)=>q[i]||0),r];
    }
    function determinant(matrix,zero,one,plus,times,minus) {
        if (!matrix.length) return one;
        let value=zero;
        for (let j=0;j<matrix.length;j++) {
            const side=matrix.slice(1).map(row=>row.filter((_,k)=>k!==j));
            const term=times(matrix[0][j],determinant(side,zero,one,plus,times,minus));
            value=plus(value,j%2 ? minus(term) : term);
        }
        return value;
    }
    function quotient(f) {
        const rem = a=>div(a,f)[1];
        const v=x=>trim([x]);
        const plus=(...xs)=>xs.reduce(add,[]);
        const mt=(...xs)=>xs.reduce((u,w)=>rem(mul(u,w)),[1]);
        const pow=(a,k)=>mt(...Array(k).fill(a));
        const sc=(a,k)=>scale(a,k);
        const rat=(a,k)=>scale(a,fi(k));
        function inv(a) {
            let d=f, e=a, u=[], w=[1];
            while (e.length) {
                const [q,r]=div(d,e);
                const z=sub(u,mul(q,w));
                [d,e,u,w]=[e,r,w,z];
            }
            check(d.length===1,"nonunit in cubic quotient");
            const b=rem(scale(u,fi(d[0])));
            check(sub(mt(a,b),[1]).length===0,"incorrect quotient inverse");
            return b;
        }
        const qt=(a,b)=>mt(a,inv(b));
        const det=matrix=>determinant(matrix,[],[1],add,mt,neg);
        function norm(a) {
            const cols=[a,mt(a,[0,1]),mt(a,[0,0,1])];
            const m=Array.from({length:3},(_,i)=>cols.map(col=>col[i]||0));
            return determinant(m,0,1,(u,v)=>mod(u+v),(u,v)=>mod(u*v),u=>mod(-u));
        }
        return {v,plus,mt,pow,sc,rat,inv,qt,det,norm};
    }
    const ev=(poly,x)=>poly.reduceRight((y,c)=>mod(y*x+c),0);
    return {mod,trim,mul,scale,add,sub,fi,ev,quotient};
}

function audit(prime) {
    const r=arithmetic(prime);
    const d5=[-1,20,-120,300,-330,132];
    const fixed=Array.from({length:prime},(_,i)=>i).filter(i=>r.ev(d5,i)===0);
    check(fixed.length===5 && r.mod(132)!==0,"D5 is not fully split");
    const rows=[];
    for (const a of fixed) for (const e of fixed) if (a!==e) {
        const remaining=fixed.filter(x=>x!==a && x!==e);
        const P=remaining.reduce((f,x)=>r.mul(f,[-x,1]),[1]);
        const sigma2=P[1], sigma3=r.mod(-P[0]);
        const g3=r.add(r.scale(r.add([0,0,0,1],P),a*a),[0,a*sigma3,sigma3-a*sigma2]);
        check(g3.length===4 && g3[3]===r.mod(2*a*a),"wrong cubic leader");
        const F=r.quotient(r.scale(g3,r.fi(g3[3])));
        const {v,plus:sum,mt:mul,pow,sc,rat,qt,det,norm}=F;
        const d=r.sub, n=x=>sc(x,-1), t=[0,1];
        const alpha=qt(v(a),t), beta=remaining.map(b=>qt(v(b),t)), E=qt(v(e),t);
        const B0=x=>mul(d(x,v(1)),d(x,v(2)),d(x,alpha));
        const H=x=>mul(pow(x,2),d(v(2),x));
        const Wh=x=>rat(mul(pow(x,2),d(x,v(1)),d(sc(x,3),v(7))),3);
        const W0=x=>rat(mul(n(pow(x,3)),sum(sc(pow(x,2),3),sc(x,-15),v(20))),12);
        const b1=sc(alpha,-2), b2=sum(sc(alpha,3),v(2)), b3=n(sum(alpha,v(3)));
        const D7=rat(mul(v(-5),d(alpha,v(2)),H(alpha)),4);
        const E7v=n(mul(d(pow(alpha,2),v(4)),H(alpha)));
        const E7w=sum(W0(alpha),n(Wh(alpha)),rat(n(H(alpha)),3));

        function zeroRead(z) {
            const m1=rat(pow(z,2),2), m2=rat(pow(z,3),3), m3=rat(pow(z,4),4);
            const m4=n(sum(mul(b1,m1),mul(b2,m2),mul(b3,m3)));
            const m5=n(sum(mul(b1,m2),mul(b2,m3),mul(b3,m4)));
            const W=d(pow(z,5),sc(m4,5));
            const mu=qt(d(W,W0(z)),D7);
            return [W, [
                sum(n(m5),sc(m4,2),sc(m3,4),sc(m2,-8),mul(mu,E7v)),
                sum(m4,rat(sc(m3,-11),3),sc(m2,3),mul(mu,E7w)),
                d(m5,rat(pow(z,6),6))
            ]];
        }

        const [W7,G7]=zeroRead(alpha);
        check(d(W7,W0(alpha)).length===0,"a7 mismatch");
        const rw=G7.map(g=>qt(g,W7));
        check(d(sum(n(rw[0]),rw[1],sc(rw[2],-6)),sum(alpha,v(1))).length===0,
            "wrong paid combination");
        const ns=[[],[],[]];
        for (const b of beta) {
            const [Wb,Gb]=zeroRead(b);
            const pr=Gb.map((x,j)=>d(x,mul(rw[j],Wb)));
            check(d(sum(n(pr[0]),pr[1],sc(pr[2],-6)),mul(d(b,alpha),Wb)).length===0,
                "wrong pure scalar identity");
            for (let j=0;j<3;j++) ns[j].push(qt(pr[j],B0(b)));
        }
        const rank=det(ns);

        // A_j(0,Z) by exact three-point interpolation at the fixed betas.
        const A=ns.map(row=>{
            const c=[[],[],[]];
            for (let j=0;j<3;j++) {
                const b=beta[j], [p,q]=beta.filter((_,k)=>k!==j);
                const a=qt(row[j],mul(b,d(b,p),d(b,q)));
                c[0]=sum(c[0],mul(a,p,q));
                c[1]=d(c[1],mul(a,sum(p,q)));
                c[2]=sum(c[2],a);
            }
            return c;
        });
        const f=A[2], g=A[0].map((x,j)=>d(x,A[1][j]));
        const z=[];
        const syl=det([
            [f[2],f[1],f[0],z], [z,f[2],f[1],f[0]],
            [g[2],g[1],g[0],z], [z,g[2],g[1],g[0]]
        ]);
        const coefficients=[[],b1,b2,b3,[1]];
        const primitive=(x,shift)=>sum(...coefficients.map((c,j)=>rat(mul(c,pow(x,j+shift+1)),j+shift+1)));
        const e0=primitive(E,0), e1=d(primitive(E,1),mul(E,e0));
        const checks=[rank,e0,e1,...beta.map(x=>primitive(x,0)),f[2],g[2],syl,
            t,alpha,d(alpha,v(1)),d(alpha,v(2)),D7,W7];
        const norms=checks.map(norm);
        check(norms.every(x=>x!==0), "zero required finite norm at "+[prime,a,e,norms]);
        rows.push(norms);
    }
    check(rows.length===20,"wrong orientation count");
    return rows[0].map((_,j)=>rows.reduce((prod,row)=>r.mod(prod*row[j]),1));
}

const expected = {
    653: [596,626,476,101,337,50,425,110,77,1,511,388,449,213,109],
    787: [529,208,389,103,294,724,425,73,777,699,292,710,176,440,256]
};
for (const name of Object.keys(expected)) {
    const p=Number(name), vals=audit(p);
    check(vals.join(",")===expected[p].join(","),"checksum mismatch");
    console.log(p, "20 orientations of the whole cubic quotient:", vals.join(" "));
}
