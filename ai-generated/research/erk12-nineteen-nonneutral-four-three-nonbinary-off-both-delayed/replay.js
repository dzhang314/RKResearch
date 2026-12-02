"use strict";

// Deterministic exact modular replay. All Number values are integers of
// size O(p^2) before reduction; p < 1500, well inside exact range.
// Quotient is the entire finite algebra F_p[t]/(monic f5), not a numerical root.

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
    const R=arithmetic(prime), d=[-1,20,-120,300,-330,132];
    const roots=Array.from({length:prime},(_,x)=>x).filter(x=>R.ev(d,x)===0);
    check(roots.length===5,"not split");
    let products=null, bad=[];
    for(const a of roots)for(const e of roots)if(a!==e) {
      try {
        const P=roots.filter(x=>x!==a&&x!==e).reduce((f,z)=>R.mul(f,[-z,1]),[1]);
        const w=R.mod(-P[2]), k=P[1], n=R.mod(-P[0]);
        const f=R.scale([-n,3*k,-8*w,20],R.fi(20));
        const F=R.quotient(R.trim(f)); const {v,mt:mul,plus:sum,sc,qt,pow,norm,rat}=F;
        const sub=R.sub, neg=x=>sc(x,-1), t=[0,1];
        const AA=R.add(P,[0,0,0,1]), m=qt(v(n),AA), s=qt(sub(sc(t,k),v(n)),AA);
        const D=sum(m,sc(s,-2),v(4)), q=sum(sc(m,2),sc(s,-5),v(12));
        const u=qt(v(a),t), u2=pow(u,2), u3=pow(u,3), u4=pow(u,4), u5=pow(u,5);
        const j= sum(sc(m,5), sc(s,-11),v(20));
        const ew= sum(mul(m,sum(sc(m,10),sc(s,-25),v(40))),
            mul(j,sum(sc(m,10),sc(s,-39),v(60))),sc(pow(j,2),-9));
        const B=mul(u,sub(u,v(1)),sub(u,v(2)),sum(u2,neg(mul(s,u)),m));
        const H=mul(u2,sub(v(2),u));
        const pa=sum(H,qt(sc(mul(sub(u,v(1)),sum(u2,neg(mul(s,u)),m)),4),q));
        const W0=sum(rat(neg(u5),4),rat(sc(u4,5),4),rat(sc(u3,-5),3));
        const W1=rat(sum(v(14),sc(u2,-3),sc(u,-3)),12);
        const L=mul(sub(v(1),u),sum(v(1),qt(sum(u,v(2),neg(s)),sc(D,3))));
        const UV=[W0,sub(W1,L)];
        const HV=qt(mul(sub(v(1),u),sum(sc(m,4),sc(s,-9),u,v(18))),D);
        const HW=qt(mul(sub(v(2),u),sub(u,v(1)),sum(u,v(2),neg(s))),sc(D,3));
        const cv4=sum(u2,u,v(-3),neg(L));
        const body=value=>{
            const m1=rat(sub(u2,value),2),m2=rat(sub(u3,value),3);
            const m3=rat(sum(u4,mul(sub(u,v(2)),value)),4);
            const m4=rat(sum(u5,mul(cv4,value)),5);
            const b1=sc(m,2),b2=neg(sum(sc(m,3),sc(s,2))),b3=sum(m,sc(s,3),v(2)),b4=neg(sum(s,v(3)));
            const m5=neg(sum(mul(b1,m1),mul(b2,m2),mul(b3,m3),mul(b4,m4)));
            const av=mul(sub(v(1),u),value);
            return [
                sum(sc(av,4),neg(m5),sc(m4,2),sc(m3,4),sc(m2,-8),neg(mul(HV,value))),
                sum(m4,rat(sc(m3,-11),3),sc(m2,3),rat(neg(av),3),neg(mul(HW,value)))
            ];
        };
        const F0=body(v(0)), F1=body(v(1)).map((w,j)=>sub(w,F0[j]));
        const RV=[F0[0],F1[0]], RW=[F0[1],F1[1]];
        const theta=RW.map((b,i)=>sum(b,rat(mul(sum(u,v(3)),UV[i]),5)));
        check(sub(theta[0],rat(neg(mul(u4,sum(u2,sc(u,-6),v(10)))),20)).length===0,"theta constant");
        const det=(p,q)=>sub(mul(p[0],q[1]),mul(p[1],q[0]));
        const dd=det(UV,theta), d0=rat(sc(sub(u,v(2)),5),4), e0=sub(u2,v(4));
        const slope=sub(mul(d0,det(RV,theta)),mul(e0,dd));
        const v0=sub(H,qt(mul(B,dd),slope));
        const den=sum(theta[0],mul(theta[1],v0));
        const v1=qt(mul(theta[0],sub(pa,v0)),den);
        const qv=a=>mul(a,sub(a,pa));
        const D8=mul(d0,sub(v0,H));
        const U=x=>sum(UV[0],mul(UV[1],x));
        const lam=qt(sub(qt(mul(U(v0),qv(v1)),qv(v0)),U(v1)),D8);
        const D9=mul(d0,sub(v1,H)), eta=mul(lam,D8);
        const den12=sc(mul(D,q),15);
        const Gv=[qt(sum(sc(pow(m,2),15),sc(mul(m,s),-29),sc(m,46)),den12),
            qt(neg(sum(sc(mul(m,s),10),sc(pow(s,2),-19),sc(m,40),sc(s,-54),v(160))),den12)];
        const Gw=[qt(sc(m,9),den12),qt(sum(sc(m,10),sc(s,-39),v(60)),den12),
            qt(neg(sum(sc(m,10),sc(s,-25),v(40))),den12)];
        const T=[qt(sc(m,-1),sc(mul(D,q),3)),qt(sc(j,-1),sc(mul(D,q),3))];
        const aw=rat(sum(u,v(3)),5), av=rat(sc(sum(u,v(2)),4),5);
        const addAffine=(g,l)=>{
            const g2=g[2]??[];
            return [sum(g[0],mul(l[0],T[0])),
                sum(g[1],mul(l[0],T[1]),mul(l[1],T[0])),
                sum(g2,mul(l[1],T[1]))];
        };
        const P_W=addAffine(Gw,[sum(u,aw),v(-1)]);
        const zz=qt(sub(v(1),qt(D9,D8)),eta);
        const P_V=addAffine(Gv,[sub(mul(B,sub(qt(v(1),D8),mul(zz,u))),av),mul(B,zz)]);
        const R10=F.det([
           [P_W[2],P_W[1],P_W[0],[]],[[],P_W[2],P_W[1],P_W[0]],
           [P_V[2],P_V[1],P_V[0],[]],[[],P_V[2],P_V[1],P_V[0]]
        ]);
        const E=qt(v(e),t), E3=pow(E,3), E4=pow(E,4), E5=pow(E,5);
        const WH= sum(rat(neg(E5),4),rat(sc(E4,5),4),rat(sc(E3,-5),3));
        const miss10 = sum(rat(E5,5),rat(sc(E4,-11),12),E3,
            neg(mul(sub(sub(E,u),aw),WH)));
        const vals=[j,ew,dd,slope,v0,v1,sub(v0,v1),qv(v0),qv(v1),den,D8,lam,
            P_W[2],P_V[2],R10,miss10].map(norm);
        if(vals.some(n=>!n))bad.push([a,e,vals]);
        products=products?products.map((p,j)=>R.mod(p*vals[j])):vals;
      }catch(e0){bad.push([a,e,e0.message]);}
    }
    return [products,bad];
}

const expected={
    1373:[659,429,396,1245,379,381,42,261,435,864,730,466,900,174,853,1208],
    491:[428,37,223,26,342,369,422,340,455,294,212,429,204,147,120,400]
};
for(const s of Object.keys(expected)) {
    const p=Number(s), [products,bad]=audit(p);
    check(bad.length===0 && products.join(",")===expected[p].join(","),
          "finite receipt failed: "+JSON.stringify({p,bad,products}));
    console.log(p,"20 orientations over the whole cubic:",products.join(" "));
}
