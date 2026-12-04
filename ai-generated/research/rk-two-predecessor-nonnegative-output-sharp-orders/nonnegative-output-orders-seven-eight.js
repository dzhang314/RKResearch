// Run with Node.js. This is the exact, compressed replay of finite tableaux.
// Each donor slot uses the indicated convex combination of preceding stages.
// The signed row coefficients in order eight arise only upon scaling by a negative abscissa.
console.log(JSON.stringify((function () {
function gcd(a,b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) [a,b] = [b,a%b];
  return a;
}
function fraction(n,d=1n) {
  if (!d) throw new Error("zero denominator");
  if (d<0n) [n,d]=[-n,-d];
  const g=gcd(n,d);
  return [n/g,d/g];
}
const add=(a,b)=>fraction(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>fraction(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>fraction(a[0]*b[1],a[1]*b[0]);
const zero=[0n,1n], one=[1n,1n];


function eq(a,b) { return a[0]===b[0] && a[1]===b[1]; }
function assert(ok,message) { if(!ok) throw new Error(message); }
function pow(a,n) { return [a[0]**BigInt(n),a[1]**BigInt(n)]; }
function sum(xs) { return xs.reduce(add,zero); }

const half=fraction(1n,2n), variance=fraction(1n,3n);
function symmetricPair(x,mass) {
  const y=div(sub(zero,variance),x);
  const a=div(sub(zero,y),sub(x,y)), b=div(x,sub(x,y));
  const clock=x=>mul(half,add(one,x));
  const w=mul(half,mass);
  return [[clock(x),clock(y),a,b,w],[clock(sub(zero,x)),clock(sub(zero,y)),a,b,w]];
}
function parameterSquared(x) { return pow(sub(x,div(variance,x)),2); }
const second=fraction(4n,15n);
function makeStencil(x,y) {
  const u=parameterSquared(x), v=parameterSquared(y);
  assert(sub(second,u)[0]>0n && sub(v,second)[0]>0n,"Invalid mixture");
  const mass=div(sub(second,u),sub(v,u));
  return [...symmetricPair(x,sub(one,mass)),...symmetricPair(y,mass)];
}
function scaled(rows,factor) {
  return rows.map(([x,y,a,b,w])=>[x,y,a,b,mul(w,factor)]);
}
function moment(rows,k) {
  return sum(rows.map(([x,y,a,b,w])=>mul(w,add(mul(a,pow(x,k)),mul(b,pow(y,k))))));
}

const base=makeStencil(fraction(2n,3n),one);
const broad=makeStencil(fraction(2n,3n),fraction(1000n));
const exactSixth=fraction(1n,7n);
const error=sub(moment(base,6),exactSixth);
const broadError=sub(moment(broad,6),exactSixth);
assert(error[0]>0n,"Expected a positive base error");

const nodes=Array.from({length:8},(_,i)=>fraction(BigInt(i),7n));
const weights=[751n,3577n,1323n,2989n,2989n,1323n,3577n,751n].map(n=>fraction(n,17280n));
const epsilon=fraction(1n,10000000n), minusOne=fraction(-1n);
const corrected=weights.map((w,i)=>{
  const lagrange=nodes.reduce((acc,t,j)=>j===i?acc:mul(acc,div(sub(minusOne,t),sub(nodes[i],t))),one);
  return sub(w,mul(epsilon,lagrange));
});
const requiredError=mul(error,div(add(fraction(1n,8n),epsilon),epsilon));
const lambda=div(sub(requiredError,error),sub(broadError,error));
assert(lambda[0]>0n && sub(one,lambda)[0]>0n,"Failed error bracket");
const exceptional=[...scaled(base,sub(one,lambda)),...scaled(broad,lambda)];
const groupsSeven=nodes.map((t,i)=>[t,weights[i],base]);
const groupsEight=[...nodes.map((t,i)=>[t,corrected[i],base]),[minusOne,epsilon,exceptional]];
const scenarios=[[7,groupsSeven],[8,groupsEight]];
for(const [order,groups] of scenarios) {
  for(const [t,w,rows] of groups) {
    assert(w[0]>0n,"Negative outer weight");
    for(const [x,y,a,b,weight] of rows) {
      assert([a,b,weight].every(z=>z[0]>0n),"Negative conditional weight");
      if(order===7) assert([t,x,y].every(z=>z[0]>=0n && sub(one,z)[0]>=0n),"Clock outside [0,1]");
    }
    for(let k=0;k<=5;k++) assert(eq(moment(rows,k),fraction(1n,BigInt(k+1))),"Low inner moment");
  }
  for(let k=0;k<order;k++) {
    assert(eq(sum(groups.map(([t,w])=>mul(w,pow(t,k)))),fraction(1n,BigInt(k+1))),"Outer moment");
  }
}

const trees=[{id:0,size:1,children:[],density:1n}];
for(let order=2;order<=8;order++) {
  const layer=[];
  function addForest(left,start,children) {
    if(!left) {
      const density=children.reduce((n,t)=>n*t.density,BigInt(order));
      layer.push({id:trees.length+layer.length,size:order,children,density});
      return;
    }
    for(let i=start;i<trees.length && trees[i].size<=left;i++) {
      addForest(left-trees[i].size,i,[...children,trees[i]]);
    }
  }
  addForest(order-1,0,[]);
  trees.push(...layer);
}

const cache=new Map();
function profile(grade,t,children) {
  if(!children.length) return one;
  if(!grade || !t[0]) return zero;
  const key=grade+":"+children.map(tree=>tree.id).sort((a,b)=>a-b).join(",");
  if(!cache.has(key)) cache.set(key,group(grade,one,children,base));
  return mul(pow(t,children.reduce((n,k)=>n+k.size,0)),cache.get(key));
}
function group(grade,t,children,stencil) {
  const power=children.reduce((n,k)=>n+k.size,0);
  if(!power) return one;
  return mul(pow(t,power),sum(stencil.map(([x,y,a,b,w])=>{
    let stage=zero;
    for(let mask=0;mask<(1<<children.length);mask++) {
      const left=[],right=[];
      let rightCount=0;
      for(let j=0;j<children.length;j++) {
        if(mask&(1<<j)) {
          right.push(...children[j].children);
          rightCount++;
        } else {
          left.push(...children[j].children);
        }
      }
      const rowCoeff=mul(pow(a,children.length-rightCount),pow(b,rightCount));
      const donorWeights=mul(profile(grade-1,x,left),profile(grade-1,y,right));
      stage=add(stage,mul(rowCoeff,donorWeights));
    }
    return mul(w,stage);
  })));
}

const counts=[];
for(const [order,groups] of scenarios) {
  let count=0;
  for(const tree of trees) {
    if(tree.size>order) continue;
    const actual=sum(groups.map(([t,w,stencil])=>mul(w,group(order-1,t,tree.children,stencil))));
    assert(eq(actual,fraction(1n,tree.density)),"Tree failure at order "+order+", tree "+tree.id);
    count++;
  }
  counts.push(count);
}
return {counts,baseError:error.map(String),negativeClockMass:epsilon.map(String),
  requiredError:requiredError.map(String),lambda:lambda.map(String),
  varianceGap:sub(pow(second,2),fraction(16n,315n)).map(String)};

})(), null, 2));
