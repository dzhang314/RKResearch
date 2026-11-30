"use strict";
// Exact four-site repair of the frozen actual Christoffel bank; no packages.
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const dep = path.join(__dirname, "../dirk14-christoffel-virtual-old-audit/replay.js");
const base = fs.readFileSync(dep, "utf8");
const trigger = "\nmain();";
if (base.split(trigger).length !== 2) throw Error("frozen bank entry point");
const oldBand = 'const Z7=polys.filter(t=>t.n===7).map(t=>t.r),Z8=polys.map(t=>t.r);';
const cutBand = oldBand + '\n assert(rank(polys.filter(t=>t.n===7&&t.maxChild<=3).map(t=>t.r))===2,"degree-seven child cutoff");\n assert(rank(polys.filter(t=>t.maxChild<=4).map(t=>t.r))===5,"degree-eight child cutoff");\n console.log("repair ingress: 2 grade-seven bands at child cutoff 3; 5 grade-eight at cutoff 4");';
const oldRecord = 'return {n:tt.n,r};';
const patched = base.replace(oldBand, cutBand).replace(oldRecord, 'return {n:tt.n,r,maxChild:Math.max(0,...tt.ch)};');
if (patched === base || !base.includes(oldBand) || !base.includes(oldRecord))
    throw Error("frozen band entry point");
new vm.Script(patched.replace(trigger, "") + "\n" + repair.toString() + "\n" +
    "const priorAudit=audit; audit=(...a)=>{priorAudit(...a);repair(...a)};\n" +
    "main();", { filename: dep }).runInNewContext({ console });

function repair(A, c, F, lambda) {
    const {e,z,o,p,m,d,fd,sc,zero}=F;
    const eq=(a,b,s)=>assert(zero(d(a,b)),s);
    const ne=(a,s)=>assert(!zero(a),s);
    const fp=(a,j)=>Array(j).fill(a).reduce(m,o);
    const s=c[8], mean=(u,v)=>p(m(lambda,u),m(d(o,lambda),v));
    const cv=j=>c.map(t=>e(pow(t,j)));
    const f=A[8].map((u,i)=>mean(u,A[9][i]));
    const ideal=e(div(pow(s,4),q(4))), input=cv(3);
    const eps=[d(sc(A[8],input),ideal),d(sc(A[9],input),ideal)];
    const [a,b]=eps, amp=d(a,b), sig=p(a,b);
    const x=d(m(e(q(2)),a),b), y=d(m(e(q(2)),b),a);
    const xy=m(x,y), ab=m(a,b), v2=d(z,ab), v3=m(sig,v2);
    for(let t of [a,b,x,y,amp,d(x,y),d(xy,ab)]) ne(t,"all four errors and required pivots");
    eq(mean(a,b),z,"actual old mean");
    eq(mean(fp(a,2),fp(b,2)),v2,"actual old variance");
    eq(mean(fp(a,3),fp(b,3)),v3,"actual old third moment");
    eq(d(xy,ab),m(e(q(-2)),fp(amp,2)),"pivot identity");
    eq(p(x,y),sig,"fixed cubic ratio");
    const B=A[8].map((u,i)=>fd(d(u,A[9][i]),amp));
    const lin=(t)=>f.map((u,j)=>p(u,m(t,B[j])));
    for(let i=0;i<2;i++) for(let j=0;j<10;j++)
        eq(A[8+i][j],lin(eps[i])[j],"affine law on all original physical coordinates");
    eq(sc(f,input),ideal,"mean incoming bush exact");
    eq(sc(B,input),o,"original first bad primitive normalized");
    const bo=fd(o,d(o,fd(ab,xy))), bl=fd(m(bo,v2),xy);
    const weights=[m(bo,lambda),m(bo,d(o,lambda)),fd(m(bl,y),d(y,x)),fd(m(bl,x),d(x,y))];
    weights.forEach(t=>ne(t,"actual nonzero local repair weight"));
    const err=[a,b,x,y];
    for(let j=0;j<=3;j++)
        eq(sc(weights,err.map(t=>fp(t,j))),j===0?o:z,"actual first three weighted error moments");
    const A12=A.map(r=>[...r,z,z]).concat([lin(x),lin(y)].map(r=>[...r,z,z]));
    const c12=[...c,s,s];
    for(let i=0;i<A12.length;i++) {
        eq(A12[i].reduce(p,z),e(c12[i]),"literal row sum");
        for(let j=i+1;j<A12.length;j++)eq(A12[i][j],z,"literal DIRK");
    }
    const exactCount=treecheck(A12,c12,F,t=>{
        const old=t.u.slice(0,10);
        if(t.n<=3)eq(sc(B,old),z,"all true old input trees through size three");
        const center=mean(t.u[8],t.u[9]);
        eq(fd(d(t.u[10],center),x),fd(d(t.u[11],center),y),"true pair residual rank ≤1 through eight");
        eq(sc(weights,t.u.slice(8)),center,"true four-site weighted group through eight");
    },8);
    assert(exactCount===200,"all actual 12-row profiles through eight");
    const sq=A12.slice(8).map(row=>fp(sc(row,[...input,e(pow(s,3)),e(pow(s,3))]),2));
    const cube=A12.slice(8).map(row=>fp(sc(row,[...input,e(pow(s,3)),e(pow(s,3))]),3));
    eq(sc(weights,sq),fp(ideal,2),"true size-nine double bush repaired");
    eq(sc(weights,cube),fp(ideal,3),"true size-thirteen triple bush repaired");
    const zeta=[d(fp(x,2),v2),d(fp(y,2),v2)];
    ne(d(m(x,zeta[1]),m(y,zeta[0])),"second independent pair direction at size nine");
    for(let i=0;i<2;i++)eq(d(fp([x,y][i],3),v3),
        d(m(sig,zeta[i]),m(xy,[x,y][i])),"cubic adds no third pair direction");
    const mu=j=>sub(q(1,j+2),q(1,j+3));
    const opts=Array.from({length:6},(_,j)=>Array.from({length:6},(_,k)=>mu(j+k)));
    const jp=solve(opts,Array.from({length:6},(_,j)=>neg(mu(j+6)))).concat([Q1]);
    const psi=poly([Q0,Q1,q(-1)],jp);
    assert(nz(ev(psi,s)),"normalized Jacobi lift at exterior copy");
    for(let j=0;j<=5;j++)assert(!nz(ev(ip([...Array(j).fill(Q0),...psi]),Q1)),"true Jacobi integral");
    console.log("repair: 20 affine input-axis identities; physical 200 profiles through eight");
    console.log("repair: all 4 masses and 4 amplitudes live; moments 0..3 exact; actual size-nine and size-thirteen products paid locally");
    console.log("repair: two independent pair directions, cubic recurrence and degree-eight Jacobi lift exact");
}
