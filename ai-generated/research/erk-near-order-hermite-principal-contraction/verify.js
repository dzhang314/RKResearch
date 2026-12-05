// Exact independent replay of the padded-tree signed principal-error recurrence.
// Run with Node.js. No external dependencies.
function replay(log) {
  function gcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){let t=a%b;a=b;b=t;} return a; }
  class Q {
    constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("division by zero");if(d<0n){n=-n;d=-d;}let g=gcd(n,d);this.n=n/g;this.d=d/g;}
    add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d)}
    mul(b){return new Q(this.n*b.n,this.d*b.d)}
    div(b){return new Q(this.n*b.d,this.d*b.n)}
    neg(){return new Q(-this.n,this.d)}
    eq(b){return this.n===b.n&&this.d===b.d}
    pow(k){let x=one;for(let j=0;j<k;j++)x=x.mul(this);return x}
    toString(){return String(this.n)+"/"+String(this.d)}
  }
  const q=(a,b=1)=>new Q(a,b), zero=q(0),one=q(1);
  const zvec=()=>[zero,zero], add=(a,b)=>a.map((x,i)=>x.add(b[i])),
        scale=(a,s)=>a.map(x=>x.mul(s)), veq=(a,b)=>a.every((x,i)=>x.eq(b[i]));
  const fact=n=>{let f=1n;for(let j=2;j<=n;j++)f*=BigInt(j);return f};
  const falling=(n,k)=>k>n?0n:fact(n)/fact(n-k);
  // Terms [coefficient, power x, power y], at rational initial point.
  const F=[
    [[1,0,0],[1,1,0],[2,0,1],[1,2,0],[-1,1,1],[2,0,2],[1,2,1],[-1,0,3],[1,4,0]],
    [[2,0,0],[-1,1,0],[1,0,1],[-1,2,0],[2,1,1],[1,0,2],[1,1,2],[2,3,0],[-1,1,3]]
  ];
  const y0=[q(1,3),q(-2,5)];
  const partial=(a,b)=>F.map(poly=>poly.reduce((s,[v,i,j])=>
    i<a||j<b?s:s.add(q(BigInt(v)*falling(i,a)*falling(j,b)).mul(y0[0].pow(i-a)).mul(y0[1].pow(j-b))),zero));
  const cache=new Map();
  function dF(vs){
    const k=vs.length;if(k>4)return zvec();
    let out=zvec();
    for(let bits=0;bits<(1<<k);bits++){
      let a=0,w=one;
      for(let j=0;j<k;j++){let i=(bits>>j)&1; a+=1-i;w=w.mul(vs[j][i]);}
      let key=a+","+(k-a);if(!cache.has(key))cache.set(key,partial(a,k-a));
      out=add(out,scale(cache.get(key),w));
    }
    return out;
  }
  // Ordinary one-variable power series arithmetic, independent of tree enumeration.
  function polySeries(poly,x,y,N) {
    const Z=()=>Array(N+1).fill(zero);
    function mul(a,b){let s=Z();for(let i=0;i<=N;i++)for(let j=0;j<=N-i;j++)s[i+j]=s[i+j].add(a[i].mul(b[j]));return s;}
    function pow(a,k){let s=Z();s[0]=one;for(let i=0;i<k;i++)s=mul(s,a);return s;}
    let X=Z(),Y=Z();for(let i=0;i<=N;i++){X[i]=x[i]||zero;Y[i]=y[i]||zero;}
    let out=Z();
    for(let [a,i,j] of poly){let s=mul(pow(X,i),pow(Y,j));out=out.map((v,k)=>v.add(q(a).mul(s[k])));}
    return out;
  }
  const deriv=(poly,i)=>poly.filter(t=>t[i+1]>0).map(t=>{let u=t.slice();u[0]*=u[i+1];u[i+1]--;return u});
  const Nmax=11;
  let y=[y0];
  for(let k=1;k<=Nmax;k++){
    let x=y.map(v=>v[0]),w=y.map(v=>v[1]);
    y.push(F.map(poly=>polySeries(poly,x,w,k-1)[k-1].div(q(k))));
  }
  // Independent enumeration of non-plane rooted trees, with exact density and symmetry.
  let trees=[],by=Array.from({length:Nmax+1},()=>[]);
  function insert(n,ch){
    let den=BigInt(n),sym=1n;
    let counts=new Map();
    for(let i of ch){let t=trees[i];den*=t.den;sym*=t.sym;counts.set(i,(counts.get(i)||0)+1);}
    for(let c of counts.values())sym*=fact(c);
    let id=trees.length;
    trees.push({n,ch:ch.slice(),den,sym,f:dF(ch.map(i=>trees[i].f))});
    by[n].push(id);
  }
  insert(1,[]);
  for(let n=2;n<=Nmax;n++){
    let lim=trees.length;
    function walk(rem,start,ch){
      if(rem===0){insert(n,ch);return;}
      for(let i=start;i<lim;i++){let m=trees[i].n;if(m>rem)break;ch.push(i);walk(rem-m,i,ch);ch.pop();}
    }
    walk(n-1,0,[]);
  }
  const exactWeight=t=>scale(t.f,q(1,t.den*t.sym));
  for(let k=1;k<=Nmax;k++){
    let s=by[k].reduce((s,id)=>add(s,exactWeight(trees[id])),zvec());
    if(!veq(s,y[k]))throw Error("Exact Taylor sum mismatch at "+k);
  }
  log("Independent rooted-tree and direct polynomial Taylor coefficients agree through grade "+Nmax+".");
  for(let p=5;p<=10;p++){
    let n=p+1,odd=p%2===1,r=odd?(p-1)/2:(p-2)/2;
    // Choose independent rational terminal values; the identity is linear in them.
    let E=odd?{E0:q(3,7),Ec:q(-2,9)}:{E0:q(-5,8),E10:q(2,3),E20:q(4,9),Ec:q(-1,11),E11:q(7,13)};
    let R=new Map();
    function padded(id){
      if(R.has(id))return R.get(id);
      let heavy=trees[id].ch.filter(i=>trees[i].n>r),v;
      if(heavy.length===0)v=E.E0;
      else if(heavy.length===2){if(odd||trees[id].n!==n)throw Error("double heavy classification");v=E.E11;}
      else if(heavy.length===1){
        let u=heavy[0],m=trees[u].n;
        if(n-m<=r)v=q(-m,n-m).mul(padded(u));
        else if(odd){if(m!==r+1)throw Error("odd terminal");v=E.Ec;}
        else if(m===r+1)v=E.E10;
        else if(m===r+2)v=trees[u].ch.some(i=>trees[i].n>r)?E.Ec:E.E20;
        else throw Error("even terminal");
      }else throw Error("too many heavy children");
      R.set(id,v);return v;
    }
    let X=y.slice(0,r+1).map(v=>v[0]),Y=y.slice(0,r+1).map(v=>v[1]);
    let G=F.map(poly=>polySeries(poly,X,Y,n-1));
    let J=F.map(poly=>[0,1].map(i=>polySeries(deriv(poly,i),X,Y,n-1)));
    function ja(k,v){return J.map(a=>a[0][k].mul(v[0]).add(a[1][k].mul(v[1])));}
    let Z=[zvec()];
    function S(m){
      if(odd&&m===r+1)return scale(y[m],E.Ec);
      if(!odd&&m===r+1)return scale(y[m],E.E10);
      if(!odd&&m===r+2){
        let U=scale(dF([y[r+1]]),q(1,r+2));
        return add(scale(add(y[m],scale(U,q(-1))),E.E20),scale(U,E.Ec));
      }
      return scale(Z[m],q(-m,n-m));
    }
    for(let k=1;k<=n;k++){
      let v=scale(G.map(g=>g[k-1]),E.E0);
      for(let m=r+1;m<k;m++)v=add(v,ja(k-1-m,S(m)));
      if(!odd&&k===n)v=add(v,scale(dF([y[r+1],y[r+1]]),E.E11.div(q(2))));
      Z[k]=scale(v,q(1,k));
      let direct=by[k].reduce((s,id)=>add(s,scale(exactWeight(trees[id]),padded(id))),zvec());
      if(!veq(Z[k],direct))throw Error("Padded recurrence mismatch p="+p+" k="+k);
    }
    log("p="+p+": all "+n+" padded grades agree exactly; "+by[n].length+" principal trees.");
  }
}
if(typeof process!=="undefined")replay(console.log);
