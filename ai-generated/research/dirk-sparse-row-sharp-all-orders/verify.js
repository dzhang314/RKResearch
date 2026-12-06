#!/usr/bin/env node
"use strict";
// Exact integer/rational checks for the arbitrary-diagonal sparsity theorem.
// The finite rank checks below are controls, not the proof of the general result.
const assert=(p,m="assertion failed")=>{if(!p)throw Error(m);};
const sums=(a,b)=>{let C=new Map(a);for(const [m,c] of b){let v=(C.get(m)||0)+c;if(v)C.set(m,v);else C.delete(m);}return C;};
function prod(a,b){let C=new Map;for(const [m,c]of a)for(const[n,d]of b)C.set(m+n,(C.get(m+n)||0)+c*d);return C;}
const oneM=new Map([[0n,1]]);
const fact=n=>{let a=1n;for(let j=2n;j<=BigInt(n);j++)a*=j;return a;};
const binom=(n,j)=>fact(n)/(fact(j)*fact(n-j));
function trees(maxOrder){
  const by=[[],[{o:1,ch:[],id:0,F:1n}]], all=by[1].slice();
  for(let n=2;n<=maxOrder;n++){
    let ts=[];
    function rec(rem,start,ch){
      if(!rem){let F=ch.reduce((v,i)=>v*BigInt(all[i].o)*all[i].F,1n);
        ts.push({o:n,ch:ch.slice(),id:all.length+ts.length,F});return;}
      for(let i=start;i<all.length;i++)if(all[i].o<=rem)rec(rem-all[i].o,i,[...ch,i]);
    }
    rec(n-1,0,[]);by[n]=ts;all.push(...ts);
  }
  return {by,all};
}
const {by,all}=trees(7);
function iprod(a,b){
  let c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return c;
}
function ieval(a,x){let y=0n;for(let i=a.length-1;i>=0;i--)y=y*x+a[i];return y;}

// §1: weighted Hilbert matrix factorization by integer polynomial evaluations.
for(let n=1;n<=14;n++){
  let P=[1n];for(let l=0;l<=n;l++)P=iprod(P,[BigInt(l+1),1n]);
  let Q=[];
  for(let s=0;s<n;s++){let q=[1n];for(let l=0;l<=n;l++)if(l!==s&&l!==s+1)q=iprod(q,[BigInt(l+1),1n]);Q.push(q);}
  for(let r=0;r<n;r++)for(let s=0;s<n;s++){
    let v=ieval(Q[s],-BigInt(r+1));
    if(r!==s&&r!==s+1)assert(v===0n,"bidiagonal");
    if(r===s){let d=1n;for(let l=0;l<=n;l++)if(l!==s&&l!==s+1)d*=BigInt(l-r);assert(v===d&&d!==0n);}
    assert(ieval(Q[s],BigInt(r))*BigInt(r+s+1)*BigInt(r+s+2)===ieval(P,BigInt(r)));
  }
}
console.log("PASS: weighted Hilbert two-Vandermonde factorization, sizes 1..14.");

// §2: exact modular coefficient ranks of the weight-(j+2) moment map.
const p=1009;
const mod=x=>((x%p)+p)%p;
const inv=Array(p).fill(0);
for(let a=1;a<p;a++)for(let b=1;b<p;b++)if(a*b%p===1){inv[a]=b;break;}
function rankRows(rows,n){
  let piv=new Map;
  for(let c of rows){
    for(let i=0;i<n;i++){
      let a=c[i];if(!a)continue;
      if(piv.has(i)){let r=piv.get(i);for(let j=i;j<n;j++)c[j]=mod(c[j]-a*r[j]);}
      else{let z=inv[a];for(let j=i;j<n;j++)c[j]=mod(c[j]*z);piv.set(i,c);break;}
    }
    if(piv.size===n)break;
  }
  return piv.size;
}
function momentMonomials(w){
  let ans=[];
  function rec(rem,j,ls){
    if(rem===0){ans.push(ls);return;}
    for(let a=j;a+2<=rem;a++)rec(rem-a-2,a,[...ls,a]);
  }
  rec(w,0,[]);return ans;
}
function perms(n){
  if(!n)return [[]];
  return perms(n-1).flatMap(t=>Array.from({length:n},(_,i)=>[...t.slice(0,i),n-1,...t.slice(i)]));
}
for(let k=1;k<=3;k++){
  let E=(k+1)*(k+2), B=BigInt(E+1);
  const A=Array.from({length:k},(_,i)=>B**BigInt(i)),
        Y=Array.from({length:k},(_,i)=>B**BigInt(k+i));
  const atom=(j,offset)=>new Map(A.map((a,i)=>[a+Y[i]*BigInt(j+offset),1]));
  function image(ls,offset){let z=oneM;for(let j of ls)z=prod(z,atom(j,offset));return z;}
  let total=0,defect=0;
  for(let w=0;w<=E;w++){
    let groups=new Map;
    for(let m of momentMonomials(w)){let r=m.length;if(!groups.has(r))groups.set(r,[]);groups.get(r).push(m);}
    for(let ls of groups.values()){
      let Q=ls.map(m=>image(m,0));let mon=new Set(Q.flatMap(q=>[...q.keys()]));
      // Constrained amplitudes: check the exact injective monomial shift.
      for(let j=0;j<ls.length;j++){
        let R=image(ls[j],1), shifted=new Map;
        for(let [code,c]of Q[j]){
          let q=code,newCode=code;
          for(let i=0;i<k;i++){let ai=q%B;q/=B;newCode+=ai*Y[i];}
          assert(!shifted.has(newCode));shifted.set(newCode,c);
        }
        assert(R.size===shifted.size&&[...R].every(([m,c])=>shifted.get(m)===c));
      }
      let rk=rankRows([...mon].map(m=>Int32Array.from(Q.map(q=>mod(q.get(m)||0)))),ls.length);
      total+=ls.length;defect+=ls.length-rk;
      if(w<E)assert(rk===ls.length,"injectivity below threshold");
    }
  }
  assert(defect===1,"one-dimensional first boundary control");
  // Exact determinant cancellation, independent of modular rank.
  let D=new Map, n=k+1;
  for(let pi of perms(n)){let inversions=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(pi[i]>pi[j])inversions++;
    let m=Array.from({length:n},(_,i)=>i+pi[i]);let im=image(m,0);
    if(inversions%2)im=new Map([...im].map(([a,c])=>[a,-c]));
    D=sums(D,im);
  }
  assert(D.size===0,"determinant must vanish exactly");
  console.log("PASS: k="+k+" offset-two moments, "+total+" monomials through E="+E+
              ", exact constrained shifts and first kernel dimension "+defect+" mod "+p+".");
}

// §3.2: symbolic operator degree budgets for all trees through grade five.
{
  const g=5,B=6n,L=[],weights=[];
  for(let j=0;j<g;j++){let a=[];for(let m=0;m<=j+1;m++){a.push(B**BigInt(weights.length));weights.push(j+1-m);}L.push(a);}
  function times(a,b){let c=Array.from({length:a.length+b.length-1},()=>new Map);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=sums(c[i+j],prod(a[i],b[j]));return c;}
  function op(a){let b=Array.from({length:a.length+1},()=>new Map);
    for(let j=0;j<a.length;j++)for(let m=0;m<=j+1;m++){
      b[m]=sums(b[m],new Map([...a[j]].map(([q,c])=>[q+L[j][m],c])));
    }return b;}
  let polys=[[oneM]],count=0,terms=0;
  for(let t of all.slice(1)){if(t.o>g+1)break;let z=[oneM];for(let u of t.ch)z=times(z,op(polys[u]));
    polys[t.id]=z;count++;
    for(let j=0;j<z.length;j++)for(let [code,c]of z[j]){
      assert(c!==0);let ordinary=0,weight=j,q=code;
      for(let i=0;i<weights.length;i++){let e=Number(q%B);q/=B;ordinary+=e;weight+=e*weights[i];}
      assert(q===0n&&ordinary===t.o-1&&weight===t.o-1,"operator grading");terms++;
    }
  }
  console.log("PASS: arbitrary-J homogeneous ordinary/weighted degree, "+(count+1)+" trees, "+terms+" nonleaf monomials.");
}

// §3.1 and translation: independent exact integer operator evaluations.
let seed=314159;
function rand(a,b){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt(a+seed%(b-a+1));}
function evalModels(L,g){
  let P=[[1n]];
  function apply(a){let b=Array(a.length+1).fill(0n);for(let j=0;j<a.length;j++)for(let m=0;m<=j+1;m++)b[m]+=a[j]*L[j][m];return b;}
  for(let t of all.slice(1)){if(t.o>g+1)break;let z=[1n];for(let u of t.ch)z=iprod(z,apply(P[u]));P[t.id]=z;}
  return P;
}
function shift(a,xi){let b=Array(a.length).fill(0n);
  for(let j=0;j<a.length;j++)for(let m=0;m<=j;m++)b[m]+=a[j]*binom(j,m)*xi**BigInt(j-m);
  return b;}
function translated(L,xi){
  return L.map((_,j)=>{
    let mon=Array(j+1).fill(0n);mon[j]=1n;let a=shift(mon,-xi),b=Array(j+2).fill(0n);
    for(let l=0;l<a.length;l++)for(let m=0;m<=l+1;m++)b[m]+=a[l]*L[l][m];
    return shift(b,xi);
  });
}
let comparisons=0;
for(let k=0;k<=3;k++)for(let g=1;g<=5;g++)for(let trial=0;trial<8;trial++){
  let a=Array.from({length:k},()=>rand(-2,2)),x=Array.from({length:k},()=>rand(-2,2)),
      c=rand(-2,2),gamma=c-a.reduce((z,v)=>z+v,0n);
  let L=Array.from({length:g},(_,j)=>Array.from({length:j+2},()=>rand(-3,3)));
  L[0][0]=c;for(let j=1;j<g;j++)L[j][0]=a.reduce((z,v,i)=>z+v*x[i]**BigInt(j),0n);
  let P=evalModels(L,g),w=[1n],xi=rand(-2,2),P2=evalModels(translated(L,xi),g);
  for(let t of all.slice(0,P.length)){
    if(t.id){let z=1n;for(let u of t.ch)z*=gamma*w[u]+a.reduce((v,b,i)=>v+b*ieval(P[u],x[i]),0n);w[t.id]=z;}
    assert(w[t.id]===P[t.id][0],"self-stage recursion");
    assert(P2[t.id][0]===ieval(P[t.id],xi),"translation");comparisons+=2;
  }
}
console.log("PASS: "+comparisons+" exact arbitrary-J self-stage and translation comparisons.");

// Independent universal one-predecessor order-six witness.
// Every selected coefficient minor through grade five has diagonal 1.
function pathPolys(g){
  const B=BigInt(g+1),X=Array.from({length:2*(g+1)},(_,i)=>B**BigInt(i)),cache=new Map;
  function pol(t,d){let key=t.id+":"+d;if(cache.has(key))return cache.get(key);
    let z=oneM;for(let u of t.ch){let q=prod(new Map([[X[2*d],1]]),pol(all[u],d));
      if(d<g)q=sums(q,prod(new Map([[X[2*d+1],1]]),pol(all[u],d+1)));z=prod(z,q);}
    cache.set(key,z);return z;
  }
  return by[g+1].map(t=>pol(t,0));
}
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){assert(d!==0n);if(!n)return [0n,1n];let z=gcd(n,d)*(d<0n?-1n:1n);return[n/z,d/z];}
const qa=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const qm=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const qe=(a,b)=>a[0]===b[0]&&a[1]===b[1];
let lag=[];
for(let t=0;t<=5;t++){let u=[1n],d=1n;for(let j=0;j<=5;j++)if(j!==t){u=iprod(u,[-BigInt(j),1n]);d*=BigInt(t-j);}lag[t]=u.map(v=>Q(v,d));}
let blocks=new Map,selected=0;
function emit(z,w){
  if(!w[0])return;
  let len=2;while(len<z.length&&z[len-1]!==0n)len+=2;
  let key=z.slice(0,len).join(",");
  let v=qa(blocks.get(key)||Q(0n),w);
  if(v[0])blocks.set(key,v);else blocks.delete(key);
}
for(let g=0;g<=5;g++){
  let ts=by[g+1],P=pathPolys(g),mon=[...new Set(P.flatMap(q=>[...q.keys()]))],
      rows=mon.map(m=>P.map(q=>q.get(m)||0)),rem=new Set(ts.map((_,i)=>i)),basis=[];
  while(rem.size){
    let pick=null;
    for(let r=0;r<rows.length;r++){
      let a=[...rem].filter(i=>rows[r][i]!==0);
      if(a.length===1&&rows[r][a[0]]===1){pick=[r,a[0]];break;}
    }
    assert(pick,"unit coefficient peel");basis.push(pick);rem.delete(pick[1]);
  }
  selected+=basis.length;
  let target=ts.map(t=>{let d=BigInt(t.o)*t.F;assert(720n%d===0n);return 720n/d;});
  for(let i=basis.length-1;i>=0;i--){
    let [r,j]=basis[i],l=target[j];for(let h=0;h<target.length;h++)target[h]-=l*BigInt(rows[r][h]);
    if(!l)continue;
    let alpha=Array(12).fill(0);if(g){let q=mon[r],B=BigInt(g+1);for(let h=0;h<alpha.length;h++){alpha[h]=Number(q%B);q/=B;}assert(q===0n);}
    assert(alpha.reduce((z,a)=>z+a,0)===g);
    let den=720n*alpha.reduce((z,a)=>z*fact(a),1n),u=Array(12).fill(0n);
    function rec(h,sgnCoeff){
      if(h===alpha.length){
        for(let t=0;t<=5;t++)emit(u.map(v=>v*BigInt(t)),qm(Q(l*sgnCoeff,den),lag[t][g]));
        return;
      }
      for(let v=0;v<=alpha[h];v++){u[h]=BigInt(v);rec(h+1,sgnCoeff*binom(alpha[h],v)*((alpha[h]-v)%2?-1n:1n));}
    }
    rec(0,1n);
  }
  assert(target.every(v=>v===0n));
}
let expected=all.filter(t=>t.o<=6).map(t=>Q(1n,BigInt(t.o)*t.F)),actual=expected.map(()=>Q(0n)),stages=0;
for(let [key,w]of blocks){
  let z=key.split(",").map(BigInt),n=z.length/2;stages+=n;
  let needed=w[1];for(let q of [2n,3n,5n])while(needed%q===0n)needed/=q;assert(needed===1n,"paid denominator");
  let V=Array.from({length:n},()=>[1n]);
  for(let t of all.slice(1,expected.length))for(let d=n-1;d>=0;d--){
    let v=1n;for(let u of t.ch)v*=z[2*d]*V[d][u]+(d+1<n?z[2*d+1]*V[d+1][u]:0n);V[d][t.id]=v;
  }
  for(let i=0;i<actual.length;i++)actual[i]=qa(actual[i],qm(w,Q(V[0][i])));
}
assert(actual.every((v,i)=>qe(v,expected[i])),"universal order-six witness");
console.log("PASS: "+selected+" unit profile-minor columns; exact one-predecessor order-six witness, "+
            blocks.size+" disjoint path blocks / "+stages+" stages, all "+actual.length+
            " rooted conditions and paid denominators.");
