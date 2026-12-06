#!/usr/bin/env node
"use strict";
// Exact rational verification of positive, one-more-order sparse constructions.
// Generates actual finite disjoint path/tree blocks, not just predicted moments.
const assert=(p,m="assertion failed")=>{if(!p)throw Error(m);};
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(a,b=1){a=BigInt(a);b=BigInt(b);assert(b!==0n);if(!a)return[0n,1n];let g=gcd(a,b)*(b<0n?-1n:1n);return[a/g,b/g];}
const z=Q(0),o=Q(1),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),
      neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),
      mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),
      eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],
      cmp=(a,b)=>{let v=a[0]*b[1]-b[0]*a[1];return v<0n?-1:v>0n?1:0;},
      pos=a=>a[0]>0n,zero=a=>a[0]===0n,
      sm=a=>a.reduce(add,z),pr=a=>a.reduce(mul,o),
      str=a=>a[0]+"/"+a[1];
function pow(a,n){let b=o;for(let i=0;i<n;i++)b=mul(b,a);return b;}
const I=j=>Q(1,j+1),moment=(nodes,w,j)=>sm(nodes.map((x,i)=>mul(w[i],pow(x,j))));
function solveMoments(nodes,lambda=z){
  let n=nodes.length,A=Array.from({length:n},(_,j)=>[
    ...nodes.map(x=>pow(x,j)),sub(I(j),lambda)]);
  for(let j=0;j<n;j++){
    let p=j;while(p<n&&zero(A[p][j]))p++;assert(p<n,"singular grid");
    [A[p],A[j]]=[A[j],A[p]];
    let d=A[j][j];for(let h=j;h<=n;h++)A[j][h]=div(A[j][h],d);
    for(let i=0;i<n;i++)if(i!==j){
      let a=A[i][j];if(!zero(a))for(let h=j;h<=n;h++)A[i][h]=sub(A[i][h],mul(a,A[j][h]));
    }
  }
  let w=A.map(row=>row[n]);assert(w.every(pos),"positive dense quadrature weights");
  for(let j=0;j<n;j++)assert(eq(moment(nodes,w,j),sub(I(j),lambda)));
  return w;
}
function allWeightedMonomials(g){
  let ls=[];
  function rec(r,start,cur){ls.push(cur);for(let j=start;j+1<=r;j++)rec(r-j-1,j,[...cur,j]);}
  rec(g,0,[]);return ls;
}
// Generic support reduction, with barycentric null vector on m+1 active nodes.
// Used to independently check the weighted-mixture lemma in larger small cases.
function reduceSupport(nodes,weights,m){
  let leaves=[];
  function rec(w,p){
    let act=w.map((a,i)=>pos(a)?i:-1).filter(i=>i>=0);
    if(act.length<=m){leaves.push({prob:p,nodes:act.map(i=>nodes[i]),w:act.map(i=>w[i])});return;}
    let J=act.slice(0,m+1),d=weights.map(()=>z);
    for(let i of J)d[i]=div(o,pr(J.filter(j=>j!==i).map(j=>sub(nodes[i],nodes[j]))));
    for(let j=0;j<m;j++)assert(zero(moment(nodes,d,j)),"null direction");
    let t1=null,t2=null;
    for(let i of J){if(pos(d[i])){let s=div(w[i],d[i]);if(t2===null||cmp(s,t2)<0)t2=s;}
      else{let s=div(w[i],neg(d[i]));if(t1===null||cmp(s,t1)<0)t1=s;}}
    assert(t1&&t2&&pos(t1)&&pos(t2));let s=add(t1,t2);
    let w1=w.map((a,i)=>add(a,mul(t1,d[i]))),w2=w.map((a,i)=>sub(a,mul(t2,d[i])));
    assert(w1.every(a=>cmp(a,z)>=0)&&w2.every(a=>cmp(a,z)>=0));
    assert(w1.filter(pos).length<act.length&&w2.filter(pos).length<act.length);
    rec(w1,mul(p,div(t2,s)));rec(w2,mul(p,div(t1,s)));
  }
  rec(weights,o);return leaves;
}
let genericChecks=0;
for(let g=1;g<=9;g++){
  let m=Math.max(1,Math.floor(g/2)),N=g+2,
      xs=Array.from({length:N},(_,i)=>Q(i+1,N+1)),w=xs.map((_,i)=>Q(i+2,N+3)),
      L=reduceSupport(xs,w,m),u=Array.from({length:g},(_,j)=>moment(xs,w,j));
  assert(eq(sm(L.map(r=>r.prob)),o));
  for(let r of L){
    assert(r.nodes.length<=m&&r.w.every(pos));
    for(let j=0;j<m;j++)assert(eq(moment(r.nodes,r.w,j),u[j]));
  }
  for(let mon of allWeightedMonomials(g)){
    let actual=sm(L.map(r=>mul(r.prob,pr(mon.map(j=>moment(r.nodes,r.w,j)))))),
        expected=pr(mon.map(j=>u[j]));
    assert(eq(actual,expected),"weighted mixture identity");genericChecks++;
  }
}
console.log("PASS: "+genericChecks+" exact weighted-monomial positive-support reduction identities, grades 1..9.");

// Rational k=2 order-six witnesses. For low grades use exact one- or two-node
// local rules to avoid unnecessary copies. For high grades use the mixture lemma.
const X4=[Q(1,8),Q(3,8),Q(5,8),Q(7,8)];
const X5=[Q(1,20),Q(1,4),Q(1,2),Q(3,4),Q(19,20)];
const X6=[Q(1,30),Q(1,6),Q(3,8),Q(5,8),Q(5,6),Q(29,30)];
const outW=solveMoments(X6),nextResidual=sub(mul(Q(7),moment(X6,outW,6)),o);
assert(!zero(nextResidual),"next bush must fail");
function pairDecomp(nodes,w,mass,mean){
  let p=w.map(a=>div(a,mass)),L=[],R=[],rules=[];
  for(let i=0;i<nodes.length;i++){
    let c=cmp(nodes[i],mean);
    if(c<0)L.push(i);else if(c>0)R.push(i);
    else if(pos(p[i])){rules.push({prob:p[i],nodes:[nodes[i]],w:[mass]});p[i]=z;}
  }
  let i=0,j=0;
  while(i<L.length&&j<R.length){
    let l=L[i],r=R[j],dl=sub(mean,nodes[l]),dr=sub(nodes[r],mean),
      a=mul(p[l],dl),b=mul(p[r],dr),v=cmp(a,b)<=0?a:b;
    if(pos(v)){
      let u=div(v,dl),w1=div(v,dr),prob=add(u,w1);
      rules.push({prob,nodes:[nodes[l],nodes[r]],w:[mul(mass,div(u,prob)),mul(mass,div(w1,prob))]});
      p[l]=sub(p[l],u);p[r]=sub(p[r],w1);
    }
    if(zero(p[l]))i++;if(zero(p[r]))j++;
  }
  assert(p.every(zero)&&eq(sm(rules.map(r=>r.prob)),o),"complete mean coupling");
  return rules;
}
function localRules(g,lambda){
  let mass=sub(o,lambda),mean=div(sub(I(1),lambda),mass),R;
  assert(pos(mass)&&pos(mean)&&cmp(mean,o)<0);
  if(g===1)R=[{prob:o,nodes:[Q(1,2)],w:[mass]}];
  else if(g===2)R=[{prob:o,nodes:[mean],w:[mass]}];
  else if(g===3){
    let v=sub(div(sub(I(2),lambda),mass),pow(mean,2)),a=Q(1,6),b=add(mean,div(v,sub(mean,a)));
    assert(pos(v)&&cmp(a,mean)<0&&cmp(mean,b)<0&&cmp(b,o)<0);
    R=[{prob:o,nodes:[a,b],w:[mul(mass,div(sub(b,mean),sub(b,a))),
                             mul(mass,div(sub(mean,a),sub(b,a)))]}];
  }else{
    let nodes=g===4?X4:X5,w=solveMoments(nodes,lambda);
    R=pairDecomp(nodes,w,mass,mean);
  }
  assert(R.every(r=>r.nodes.length<=2&&r.nodes.every(x=>pos(x)&&cmp(x,o)<0)&&r.w.every(pos)));
  for(let mon of allWeightedMonomials(g)){
    let u=sm(R.map(r=>mul(r.prob,pr(mon.map(j=>moment(r.nodes,r.w,j)))))),
        v=pr(mon.map(j=>sub(I(j),lambda)));
    assert(eq(u,v),"local weighted moments");
  }
  return R;
}
const T=[{o:1,ch:[],F:1n}];
for(let n=2;n<=6;n++){let lim=T.length;
  function rec(r,j,c,F){if(!r){T.push({o:n,ch:c.slice(),F});return;}
    for(let i=j;i<lim&&T[i].o<=r;i++){c.push(i);rec(r-T[i].o,i,c,F*BigInt(T[i].o)*T[i].F);c.pop();}}
  rec(n-1,0,[],1n);
}
assert(T.length===37);
function actualBlock(gamma,edges){
  let phi=[o];
  for(let i=1;i<T.length;i++){
    let t=T[i],v=o;
    for(let u of t.ch)v=mul(v,add(mul(gamma,phi[u]),sm(edges.map(e=>mul(e.coeff,e.block.phi[u])))));
    phi.push(v);
  }
  let stages=1+edges.reduce((v,e)=>v+e.block.stages,0);
  assert(edges.length<=2&&edges.every(e=>pos(e.coeff))&&cmp(gamma,z)>=0);
  return {gamma,edges,phi,stages};
}
for(let gamma of [z,Q(1,1000000000000n)]){
  let memo=new Map,mixtureChecks=0;
  function make(x,g){
    let key=str(x)+":"+g;if(memo.has(key))return memo.get(key);
    let M=[];
    if(!g)M=[{prob:o,block:actualBlock(gamma,[])}];
    else{
      let lambda=div(gamma,x),rules=localRules(g,lambda);
      for(let q of rules){
        let child=q.nodes.map(a=>make(mul(x,a),g-1));
        function rec(i,prob,edges){
          if(i===child.length){
            let block=actualBlock(gamma,edges);assert(eq(block.phi[1],x),"actual root clock");
            M.push({prob,block});return;
          }
          for(let v of child[i])rec(i+1,mul(prob,v.prob),[...edges,{coeff:mul(x,q.w[i]),block:v.block}]);
        }
        rec(0,q.prob,[]);
      }
    }
    assert(eq(sm(M.map(r=>r.prob)),o));
    for(let i=0;i<T.length&&T[i].o-1<=g;i++){
      let wanted=div(pow(x,T[i].o-1),Q(T[i].F)),
          got=sm(M.map(r=>mul(r.prob,r.block.phi[i])));
      assert(eq(got,wanted),"actual profile average");mixtureChecks++;
    }
    memo.set(key,M);return M;
  }
  let roots=[],stages=0,total=T.map(()=>z);
  for(let i=0;i<X6.length;i++)for(let v of make(X6[i],5)){
    let w=mul(outW[i],v.prob);assert(pos(w));
    roots.push({weight:w,block:v.block});stages+=v.block.stages;
    for(let j=0;j<T.length;j++)total[j]=add(total[j],mul(w,v.block.phi[j]));
  }
  for(let i=0;i<T.length;i++)assert(eq(total[i],Q(1n,BigInt(T[i].o)*T[i].F)),"actual order six");
  console.log("PASS: "+(zero(gamma)?"ERK":"strict SDIRK gamma="+str(gamma))+
    " k=2 exact order6; "+roots.length+" positive output blocks / "+stages+
    " stages; all37 rooted conditions; "+mixtureChecks+" exact intermediate profile means; next bush residual "+str(nextResidual)+".");
}
