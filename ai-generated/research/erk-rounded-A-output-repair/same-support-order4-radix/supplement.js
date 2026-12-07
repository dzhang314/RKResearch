
function beta4(x,y){
 if(x.eq(O)||y.eq(O))return null;
 return q(3).sub(q(4).mul(x)).sub(q(4).mul(y)).add(q(6).mul(x).mul(y)).div(q(12).mul(O.sub(x)).mul(O.sub(y)));
}
function finish4(x,u,y,B){
 if(!x.n||!u.n||!B.n||y.eq(O))return null;
 const v=O.div(q(24).mul(B).mul(x).mul(u)),b3=O.div(q(24).mul(x).mul(u).mul(O.sub(y))),
       w=q(1,6).sub(b3.mul(u).mul(x)).sub(B.mul(v).mul(y)).div(B.mul(x)),
       b2=q(1,2).sub(b3.mul(y)).sub(B).div(x),b1=O.sub(b2).sub(b3).sub(B);
 return {x,y,u,v,w,a31:y.sub(u),a41:O.sub(w).sub(v),b1,b2,b3,b4:B};
}
function serial4(x){const y=x.mul(q(3).sub(q(4).mul(x))),B=beta4(x,y);return B===null?null:finish4(x,y,y,B)}
function generic4(x,y){
 if(!x.n||x.eq(O)||x.eq(q(1,2))||!y.n||y.eq(x)||y.eq(O))return null;
 const u=y.mul(y.sub(x)).div(q(2).mul(x).mul(O.sub(q(2).mul(x)))),B=beta4(x,y);
 return B===null?null:finish4(x,u,y,B)
}
function paid4(t){
 const {x,y,u,v,w,a31,a41,b1,b2,b3,b4}=t,z=a41.add(w).add(v),P=u.mul(x),Q=w.mul(x).add(v.mul(y));
 assert(y.eq(a31.add(u))&&z.eq(O));
 assert(b1.add(b2).add(b3).add(b4).eq(O));
 assert(b2.mul(x).add(b3.mul(y)).add(b4).eq(q(1,2)));
 assert(b2.mul(x.pow(2)).add(b3.mul(y.pow(2))).add(b4).eq(q(1,3)));
 assert(b2.mul(x.pow(3)).add(b3.mul(y.pow(3))).add(b4).eq(q(1,4)));
 assert(b3.mul(P).add(b4.mul(Q)).eq(q(1,6)));
 assert(b3.mul(y).mul(P).add(b4.mul(Q)).eq(q(1,8)));
 assert(b3.mul(u).mul(x.pow(2)).add(b4.mul(w.mul(x.pow(2)).add(v.mul(y.pow(2))))).eq(q(1,12)));
 assert(b4.mul(v).mul(P).eq(q(1,24)));
 const U=O.sub(q(2).mul(x)),V=y.sub(O),H=q(12).mul(b4).mul(O.sub(x)),lin=H.add(q(6).mul(x)).sub(q(4));
 assert(lin.mul(y).eq(H.sub(q(3)).add(q(4).mul(x))));if(!lin.n)assert(x.eq(q(1,2))&&(y.eq(Z)||y.eq(q(1,2))));
 assert(y.mul(y.sub(x)).eq(q(2).mul(P).mul(U)));
 assert(b3.mul(V).eq(b4.mul(v).neg()));
 assert(q(4).mul(P).sub(O).mul(U).sub(q(2).mul(y.add(O).sub(x)).mul(V)).eq(O));
 return t;
}
const storedKeys=["x","u","v","w","a31","a41","b1","b2","b3","b4"];
const serialDist=(a,b)=>storedKeys.map(k=>a[k].sub(b[k]).abs()).reduce(max,Z);
const sameNZ=(a,b)=>storedKeys.every(k=>(a[k].n!==0n)===(b[k].n!==0n));
function stripB(n,B){n=abs(n);if(!n)return 0n;while(true){const g=gcd(n,B);if(g===1n)return n;n/=g}}
const inB=(x,B)=>stripB(x.d,B)===1n;
const unitB=(x,B)=>stripB(x.n,B)===1n&&inB(x,B);
function primitivePoly(){
 // Integer polynomial identities in x,y,z,P.
 const key=e=>e.join(","),C=n=>new Map(n?[[key([0,0,0,0]),BigInt(n)]]:[]),X=i=>{const e=[0,0,0,0];e[i]=1;return new Map([[key(e),1n]])};
 const add=(a,b)=>{const r=new Map(a);for(const [e,c] of b){const v=(r.get(e)||0n)+c;if(v)r.set(e,v);else r.delete(e)}return r};
 const scale=(a,k)=>new Map([...a].map(([e,c])=>[e,c*BigInt(k)]).filter(([,c])=>c));
 const sub=(a,b)=>add(a,scale(b,-1)),mul=(a,b)=>{let r=new Map();for(const[e,c]of a)for(const[f,d]of b){const E=e.split(",").map(Number),F=f.split(",").map(Number),g=key(E.map((v,i)=>v+F[i]));const h=(r.get(g)||0n)+c*d;if(h)r.set(g,h);else r.delete(g)}return r};
 const [x,y,z,P]=[0,1,2,3].map(X),U=sub(C(1),scale(x,2)),V=sub(y,C(1)),g=mul(y,sub(y,x));
 const M=add(sub(sub(C(3),scale(x,4)),scale(y,4)),scale(mul(x,y),6));
 const L=sub(sub(mul(sub(C(3),scale(z,4)),U),M),scale(mul(sub(C(2),scale(x,3)),sub(y,z)),2));
 assert(sub(L,scale(mul(x,sub(z,C(1))),2)).size===0,'c4 elimination identity');
 const bez=sub(sub(mul(sub(scale(P,4),C(1)),U),scale(mul(sub(add(y,C(1)),x),V),2)),C(1));
 assert(add(bez,scale(sub(g,scale(mul(P,U),2)),2)).size===0,'Bezout identity modulo monic relation');
 return 2;
}
function egcd(a,b){let u=1n,v=0n,x=0n,y=1n;while(b){let k=a/b;[a,b]=[b,a-k*b];[u,x]=[x,u-k*x];[v,y]=[y,v-k*y]}return [a,u,v]}
const mod=(a,m)=>(a%m+m)%m;
function modq(x,m){const [g,u]=egcd(x.d,m);assert(g===1n);return mod(x.n*u,m)}
function ringPaid4(t,m){
 if(!storedKeys.every(k=>gcd(t[k].d,m)===1n))return false;
 const n=x=>modq(x,m),a=Object.fromEntries(Object.entries(t).map(([k,x])=>[k,n(x)]));
 const {x,y,u,v,w,a31,a41,b1,b2,b3,b4}=a,z=mod(a41+w+v,m),P=u*x,Q=w*x+v*y;
 assert(z===1n&&mod(a31+u,m)===y);
 for(const [g,r] of [[b1+b2+b3+b4,1],[b2*x+b3*y+b4*z,2],[b2*x*x+b3*y*y+b4*z*z,3],[b3*P+b4*Q,6],[b2*x*x*x+b3*y*y*y+b4*z*z*z,4],[b3*y*P+b4*z*Q,8],[b3*u*x*x+b4*(w*x*x+v*y*y),12],[b4*v*P,24]])assert(mod(g,m)===n(q(1,r)),'ring order equations');
 assert([x,u,v,b4,b3,mod(1n-y,m)].every(a=>gcd(a,m)===1n),'mandatory ring units');
 return true;
}
function main(){
 const polyChecks=primitivePoly(),set=new Map();for(const r of [q(1,2),q(1,3),q(1,4),q(1,9)])for(const z of orbit(r))set.set(z.str(),z);
 assert(set.size===21);
 const cand=[...set.values()].sort(cmp),ys=new Set(),yPass=[],saved=[],census=[];
 for(const r of cand){
  const x=q(3,4).mul(r),y=q(9,4).mul(r).mul(O.sub(r));ys.add(y.str());
  assert(unit6(x)&&unit6(y)&&y.eq(x.mul(q(3).sub(q(4).mul(x)))));
  if(unit6(O.sub(y)))yPass.push(x.str());
  const t=serial4(x);if(t)paid4(t);
  const valid=!!t&&storedKeys.every(k=>in6(t[k]));
  if(valid)saved.push(t);
  census.push({x:x.str(),y:y.str(),oneMinusYUnit:unit6(O.sub(y)),b4:t?t.b4.str():null,radix6Table:valid});
 }
 assert(JSON.stringify(yPass)===JSON.stringify(["-1/4","1/4","1/2","1"]));
 assert(saved.length===2&&saved[0].x.eq(q(1,4))&&saved[1].x.eq(q(1,2)));
 assert(census.find(t=>t.x==="-1/4").b4==="19/60"&&census.find(t=>t.x==="1").b4===null);
 const target=paid4(serial4(q(1,3))),targetWords=storedKeys.map(k=>target[k].str());
 assert(JSON.stringify(targetWords)===JSON.stringify(["1/3","5/9","36/25","-1","0","14/25","3/20","3/16","81/160","5/32"]));
 assert([target.b1,target.b2,target.b3,target.b4].every(x=>Z.lt(x)));
 assert(storedKeys.filter(k=>target[k].n===0n).join(",")==="a31");
 assert(saved.every(t=>!sameNZ(t,target)&&serialDist(t,target).eq(O)));
 assert(storedKeys.every(k=>format6(saved[1][k],1))&&storedKeys.every(k=>format6(saved[0][k],2)));
 let tables=[];
 const grid=[q(-2),q(-1),q(-1,2),q(-1,3),q(1,6),q(1,4),q(1,3),q(3,8),q(2,5),q(3,5),q(2,3),q(3,4),q(4,3),q(2)];
 for(const x of grid)for(const y of grid){const t=generic4(x,y);if(t)tables.push(paid4(t))}
 // All three degenerate-clock charts, including signed and nonunit parameters.
 const special=[q(-3),q(-1,2),q(1,8),q(1,4),q(1,3),q(2,5),q(1,2),q(3,4),q(1),q(2),q(5)];
 for(const u of special){tables.push(paid4(finish4(q(1,2),u,q(1,2),q(1,6))));tables.push(paid4(finish4(q(1,2),u,Z,q(1,6))));tables.push(paid4(finish4(O,q(1,8),q(1,2),u)))}
 let denseCount=0;
 for(const s of [-1,1])for(let m=-5;m<=5;m++)for(let n=-5;n<=5;n++){
  const u=up(m,n,s),t=paid4(finish4(q(1,2),u,q(1,2),q(1,6)));
  assert(storedKeys.every(k=>in6(t[k]))&&t.a41.eq(Z)&&t.u.mul(t.v).eq(q(1,2)));
  assert(t.a31.eq(Z)===u.eq(q(1,2))&&t.w.eq(Z)===u.eq(q(1,2))&&t.b2.eq(Z)===u.eq(q(1,4)));
  tables.push(t);denseCount++;
 }
 tables.push(...saved,target,paid4(generic4(q(1,3),q(2,3)))); // classical 3/8 family last
 const denseTarget=paid4(finish4(q(1,2),q(2,5),q(1,2),q(1,6)));
 assert(!unit6(denseTarget.u)&&denseTarget.v.eq(q(5,4))&&denseTarget.b3.eq(q(5,12))&&denseTarget.b2.eq(q(1,4)));
 const radices=[6n,12n,18n,30n,42n,60n,210n],membership={};let memChecks=0,ringChecks=0;
 for(const B of radices){
  let hits=0;
  for(const t of tables){const all=storedKeys.every(k=>inB(t[k],B)),units=[t.x,t.u,t.v].every(x=>unitB(x,B));assert(all===units,'radix ring membership equivalence');memChecks++;if(all){assert(unitB(t.b3,B)&&unitB(O.sub(t.y),B));hits++}}
  membership[String(B)]=hits;
 }
 for(const t of tables)for(const m of [5n,7n,11n,25n,35n,49n,55n])if(ringPaid4(t,m))ringChecks++;
 assert(Qrad([2n,3n],4)===3n&&Qrad([2n,3n],2)===2n);
 function words(t){return Object.fromEntries(storedKeys.map(k=>[k,t[k].str()]))}
 return {status:"PASS",symbolicIntegerIdentities:polyChecks,serialCandidates:census,distinctSerialClocks:[...ys],radix6Serial:saved.map(words),positiveClockWitness:words(target),exactZeroPreservingMinimum:"1",sameNonzeroSupportFeasible:false,rationalTableauChecks:tables.length,denseChartUnitExamples:denseCount,radixMembershipChecks:memChecks,radixMembershipCounts:membership,compositeResidueRingOrderChecks:ringChecks,denseChartNominal:words(denseTarget),radix6ProductConstants:{Q2:"2",Q4:"3"}};
}
