// Node.js. Rational interval certificate for a real four-stage, three-layer
// order-four DIRK with both algebraic stability and L-stability.
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a<0n ? -a : a;
}
function rat(a,b=1n) {
  if (!b) throw Error("zero denominator");
  if (b<0n) [a,b]=[-a,-b];
  const g=gcd(a,b);
  return [a/g,b/g];
}
const en = x => rat(BigInt(x));
const z = en(0), one = en(1);
const neg = x => [-x[0],x[1]];
const add = (x,y) => rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub = (x,y) => add(x,neg(y));
const mul = (x,y) => rat(x[0]*y[0],x[1]*y[1]);
const div = (x,y) => rat(x[0]*y[1],x[1]*y[0]);
const compare = (x,y) => ((d)=>d<0n?-1:d>0n?1:0)(sub(x,y)[0]);
const abs = x => x[0]<0n ? neg(x) : x;
const assert = (ok,msg) => { if (!ok) throw Error(msg); };
const point = x => [x,x];
const iadd = (x,y) => [add(x[0],y[0]),add(x[1],y[1])];
const ineg = x => [neg(x[1]),neg(x[0])];
const isub = (x,y) => iadd(x,ineg(y));
function imul(x,y) {
  const bounds = x.flatMap(a => y.map(b => mul(a,b))).sort(compare);
  return [bounds[0],bounds[3]];
}
function iinv(x) {
  assert(compare(x[0],z)>0 || compare(x[1],z)<0,"interval contains a pole");
  return [div(one,x[1]),div(one,x[0])];
}
const iz = point(z);
const isum = xs => xs.reduce(iadd,iz);
const axes = [0,1,2];
const dconst = x => [point(x), axes.map(() => iz)];
const dadd = (x,y) => [iadd(x[0],y[0]),axes.map(i => iadd(x[1][i],y[1][i]))];
const dneg = x => [ineg(x[0]),x[1].map(ineg)];
const dsub = (x,y) => dadd(x,dneg(y));
function dmul(x,y) {
  return [imul(x[0],y[0]),axes.map(i => iadd(imul(x[1][i],y[0]),imul(x[0],y[1][i])))];
}
function dinv(x) {
  const v=iinv(x[0]);
  return [v,x[1].map(a => ineg(imul(imul(v,v),a)))];
}
const ddiv = (x,y) => dmul(x,dinv(y));
const dsum = xs => xs.reduce(dadd,dconst(z));
const dc = (a,b=1) => dconst(rat(BigInt(a),BigInt(b)));
function equations(box) {
  const [t,a,d] = box.map((u,j) => [u,axes.map(i => point(en(i===j ? 1 : 0)))]);
  const u=ddiv(dadd(t,dc(1)),dsub(dc(1),t));
  const s=dsub(dsub(dc(1),a),d);
  const m=dneg(dadd(dmul(a,t),dmul(d,u)));
  const first=dmul(dc(3,10),dadd(m,dmul(dc(3),s)));
  const b=[first,dsub(s,first),a,d];
  const r=[dc(1,3),dc(-3),t,u];
  const A=b.map((_,i)=>b.map((bj,j)=>{
    if(i<j)return dc(0);
    return dmul(i===j ? dc(1,2) : dc(1),dmul(bj,dadd(dc(1),dmul(r[i],r[j]))));
  }));
  const c=A.map(dsum);
  const next=[dsum(b.map((bi,i)=>dmul(bi,dmul(r[i],c[i])))),
    dsub(dsum(b.map((bi,i)=>dmul(bi,dmul(c[i],c[i])))),dc(1,3)),
    dsub(dsum(b.map((bi,i)=>dmul(bi,dmul(c[i],dmul(c[i],c[i]))))),dc(1,4))];
  return {f:next.map(v=>v[0]),jac:next.map(v=>v[1]),b:b.map(v=>v[0]),r:r.map(v=>v[0]),A:A.map(row=>row.map(v=>v[0]))};
}
function inverse(M) {
  const N=M.map((row,i)=>[...row,...axes.map(j=>en(i===j ? 1 : 0))]);
  for (const j of axes) {
    const k=axes.find(i=>i>=j&&N[i][j][0]);
    assert(k!==undefined,"singular midpoint Jacobian");
    [N[j],N[k]]=[N[k],N[j]];
    const pivot=N[j][j];
    N[j]=N[j].map(x=>div(x,pivot));
    for (const i of axes) if(i!==j) {
      const coeff=N[i][j];
      N[i]=N[i].map((x,l)=>sub(x,mul(coeff,N[j][l])));
    }
  }
  return N.map(row=>row.slice(3));
}
const center = [2432614512275n,440137379646n,232286772742n].map(x=>rat(x,10n**12n));
const radius = rat(1n,10n**9n);
const box = center.map(x=>[sub(x,radius),add(x,radius)]);
const mid = equations(center.map(point));
const full = equations(box);
const C = inverse(mid.jac.map(row=>row.map(v=>v[0])));
const ij = (i,j) => isum(axes.map(k=>imul(point(C[i][k]),full.jac[k][j])));
const normI = x => compare(abs(x[0]),abs(x[1]))>0 ? abs(x[0]) : abs(x[1]);
for (const i of axes) {
  const residual = axes.map(k=>mul(C[i][k],mid.f[k][0])).reduce(add,z);
  const bound = axes.map(j=>normI(isub(point(en(i===j ? 1 : 0)),ij(i,j)))).reduce(add,z);
  assert(compare(abs(residual),div(radius,en(100)))<0,"center iteration displacement");
  assert(compare(bound,rat(1n,100n))<0,"contraction row bound");
}
assert(full.b.every(x=>compare(x[0],z)>0),"positive weights");
assert(full.A[1][0].every(x=>!x[0]),"first two stages are independent");
assert(compare(full.A[2][1][1],z)<0 && compare(full.A[3][2][1],z)<0,"three-layer path");
function matrixProduct(A,B) {
  return A.map(row=>B[0].map((_,j)=>row.map((x,k)=>mul(x,B[k][j])).reduce(add,z)));
}
function reflector(r) {
  const v=[one,r], factor=div(en(2),add(one,mul(r,r)));
  return v.map((x,i)=>v.map((y,j)=>sub(en(i===j ? 1 : 0),mul(factor,mul(x,y)))));
}
const firstPair = matrixProduct(reflector(en(-3)),reflector(rat(1n,3n)));
assert(firstPair.every((row,i)=>row.every((x,j)=>compare(x,en(i===j ? -1 : 0))===0)),"orthogonal first pair");
// For t != 1, (1,u) is proportional to the 45-degree rotation of (1,t),
// so the product of their two reflectors is the 90-degree rotation.
const p3 = d => sub(add(sub(mul(en(45),mul(d,mul(d,d))),mul(en(24),mul(d,d))),mul(en(12),d)),en(4));
assert(p3(z)[0]<0n && p3(rat(1n,2n))[0]>0n,"order-three witness root exists");
// Independently certify strict order three at the cubic root.
let lo=z, hi=rat(1n,2n);
for (let n=0;n<40;n++) {
  const m=div(add(lo,hi),en(2));
  if (p3(m)[0]>0n) hi=m; else lo=m;
}
const d=[lo,hi], D=n=>point(en(n));
const b3=[imul(isub(D(16),imul(D(20),d)),point(rat(1n,17n))),
  imul(iadd(D(1),imul(D(3),d)),point(rat(1n,17n))),d];
const r3=[rat(1n,4n),en(-4),en(1)];
const A3=b3.map((_,i)=>b3.map((b,j)=>i<j?iz:imul(b,point(
  mul(i===j?rat(1n,2n):one,add(one,mul(r3[i],r3[j])))))));
let ph3=b3.map(()=>point(one));
for(let k=0;k<3;k++) ph3=A3.map(row=>isum(row.map((a,j)=>imul(a,ph3[j]))));
const tall3=isub(isum(b3.map((b,i)=>imul(b,ph3[i]))),point(rat(1n,24n)));
assert(compare(tall3[0],z)>0 || compare(tall3[1],z)<0,"tall order-four failure");
let phi=full.b.map(()=>point(one));
for(let k=0;k<4;k++)phi=full.A.map(row=>isum(row.map((a,j)=>imul(a,phi[j]))));
const tallDefect=isub(isum(full.b.map((b,i)=>imul(b,phi[i]))),point(rat(1n,120n)));
assert(compare(tallDefect[0],z)>0 || compare(tallDefect[1],z)<0,"tall order-five failure");
function decimal(x) { return Number(x[0])/Number(x[1]); }
console.log(JSON.stringify({
  orderFour: {stages:4,layers:3,center:center.map(decimal),radius:decimal(radius),
    maxCenterDisplacementOverRadius:"<1/100",maxContractionRowSum:"<1/100",
    approximateTableau:mid.A.map(row=>row.map(x=>decimal(x[0]))),
    approximateWeights:mid.b.map(x=>decimal(x[0])),tallDefect:tallDefect.map(decimal)},
  orderThree: {stages:3,layers:2,rootInterval:[0,0.5],rootPolynomial:[-4,12,-24,45],tallDefect:tall3.map(decimal)}
},null,2));
