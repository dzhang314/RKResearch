// Run with Node.js. A monomial stores each exponent in a four-bit field.
function rootedTrees(maxOrder) {
  const leaf={id:0,order:1,children:[],factorial:1};
  const all=[leaf], byOrder=[[],[leaf]];
  for (let order=2;order<=maxOrder;order++) {
    const layer=[];
    function addForest(left,start,children) {
      if(!left) {
        const factorial=children.reduce((f,t)=>f*t.factorial,order);
        layer.push({id:all.length+layer.length,order,children,factorial});
        return;
      }
      for(let i=start;i<all.length && all[i].order<=left;i++) {
        addForest(left-all[i].order,i,[...children,all[i]]);
      }
    }
    addForest(order-1,0,[]);
    byOrder.push(layer);
    all.push(...layer);
  }
  return byOrder;
}
const memo=new Map();
function weight(tree,depth) {
  const key=tree.id+":"+depth;
  if (memo.has(key)) return memo.get(key);
  let result=new Map([[0n,1n]]);
  for(const child of tree.children) {
    const powers=new Map();
    for(let step=1;step<=2;step++) {
      const variable=2*depth+step-1;
      const single=1n << BigInt(variable*4);
      for(const [m,a] of weight(child,depth+step)) {
        powers.set(m+single,(powers.get(m+single)??0n)+a);
      }
    }
    const next=new Map();
    for(const [m,a] of result) for(const [n,b] of powers) {
      next.set(m+n,(next.get(m+n)??0n)+a*b);
    }
    result=next;
  }
  memo.set(key,result);
  return result;
}

const layers = rootedTrees(9);
const ranks = [];
for(let order=1;order<=9;order++) {
  const pivots=new Map();
  for(const tree of layers[order]) {
    const terms=new Map(weight(tree,0));
    while(terms.size) {
      let leading;
      for(const monomial of terms.keys()) {
        if(leading===undefined || monomial>leading) leading=monomial;
      }
      const coefficient=terms.get(leading), basis=pivots.get(leading);
      if(!basis) {
        if(coefficient!==1n && coefficient!==-1n) throw new Error("Nonunit pivot");
        pivots.set(leading,new Map([...terms].map(([m,a])=>[m,a*coefficient])));
        break;
      }
      for(const [m,a] of basis) {
        const next=(terms.get(m)??0n)-coefficient*a;
        if(next) terms.set(m,next); else terms.delete(m);
      }
    }
    if(!terms.size) throw new Error("Dependent tree polynomial");
  }
  ranks.push(pivots.size);
}
console.log(JSON.stringify({ranks,allPivotsAreUnits:true,total:ranks.reduce((a,b)=>a+b,0)}));
