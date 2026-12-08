// Exact fixed-prime GF(p^2) checker. All integer products below are within JS's exact 53-bit range at p=491.
let P=491,delta=2;
function mod(x){x%=P;return x<0?x+P:x}
function ipow(a,n){let r=1;while(n){if(n%2)r=mod(r*a);a=mod(a*a);n=Math.floor(n/2)}return r}
function iinv(a){a=mod(a);if(!a)throw Error("base zero inverse");return ipow(a,P-2)}
function init(p){P=p;delta=2;while(ipow(delta,(P-1)/2)!==P-1)delta++}
function ff(a){return mod(a)}
function ar(x){return x%P}function ai(x){return Math.floor(x/P)}
function add(a,b){return mod(ar(a)+ar(b))+P*mod(ai(a)+ai(b))}
function neg(a){return mod(-ar(a))+P*mod(-ai(a))}
function sub(a,b){return add(a,neg(b))}
function mul(a,b){let x=ar(a),y=ai(a),u=ar(b),v=ai(b);return mod(x*u+delta*y*v)+P*mod(x*v+y*u)}
function inv(a){let x=ar(a),y=ai(a),d=iinv(x*x-delta*y*y);return mod(x*d)+P*mod(-y*d)}
function div(a,b){return mul(a,inv(b))}
function pow(a,n){if(n<0)return pow(inv(a),-n);let r=1;while(n){if(n%2)r=mul(r,a);a=mul(a,a);n=Math.floor(n/2)}return r}
function iszero(a){return a===0}
function trim(a){a=a.slice();while(a.length>1&&!a.at(-1))a.pop();return a}
function pa(a,b){let c=Array(Math.max(a.length,b.length)).fill(0);for(let i=0;i<c.length;i++)c[i]=add(a[i]||0,b[i]||0);return trim(c)}
function ps(a,b){return pa(a,b.map(neg))}
function pscale(a,b){return trim(a.map(x=>mul(x,b)))}
function pm(a,b){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return trim(c)}
function pe(a,x){let s=0;for(let i=a.length-1;i>=0;i--)s=add(mul(s,x),a[i]);return s}
function pd(a){return trim(a.slice(1).map((x,i)=>mul(x,ff(i+1))))}
function pmono(a){a=trim(a);return pscale(a,inv(a.at(-1)))}
function ppow(a,n){let r=[1];while(n){if(n%2)r=pm(r,a);a=pm(a,a);n=Math.floor(n/2)}return r}
function pprod(xs){return xs.reduce((a,x)=>pm(a,[neg(x),1]),[1])}
function pcomp(a,u,v){let r=[0];for(let i=a.length-1;i>=0;i--)r=pa(pm(r,[u,v]),[a[i]]);return r}
function pdiv(a,b){let r=trim(a),q=Array(Math.max(1,a.length-b.length+1)).fill(0);b=trim(b);let iv=inv(b.at(-1));while(r.length>=b.length&&!(r.length===1&&r[0]===0)){let j=r.length-b.length,k=mul(r.at(-1),iv);q[j]=k;r=ps(r,Array(j).fill(0).concat(pscale(b,k)))}return [trim(q),r]}
function pgcd(a,b){while(!(b.length===1&&b[0]===0)){let r=pdiv(a,b)[1];a=b;b=r}return pmono(a)}
function exactDiv(a,b,msg="poly division"){let [q,r]=pdiv(a,b);if(r.some(x=>x))throw Error(msg);return q}
function lagrange(xs,vs){let r=[0];for(let i=0;i<xs.length;i++){let p=pprod(xs.filter((_,j)=>j!==i));r=pa(r,pscale(p,div(vs[i],pe(p,xs[i]))))}return r}
function syn(a,x){return exactDiv(a,[neg(x),1])}
function sqrtBase(d){for(let i=0;i<P;i++)if(mod(i*i)===d)return i;return -1}
function quadRoots(q){if(q.length!==3||q[2]!==1)throw Error("quad");let d=sub(mul(q[1],q[1]),mul(4,q[0]));if(!d)throw Error("double quad");if(ai(d))throw Error("quad discriminant not base");let s=sqrtBase(d);if(s<0){let a=sqrtBase(mod(d*iinv(delta)));if(a<0)throw Error("sqrt");s=P*a}let rr=[div(add(neg(q[1]),s),2),div(sub(neg(q[1]),s),2)];if(rr[0]===rr[1]||pe(q,rr[0])||pe(q,rr[1]))throw Error("quadratic roots check");return rr}
function det(M){M=M.map(r=>r.slice());let n=M.length,out=1;for(let i=0;i<n;i++){let j=i;while(j<n&&!M[j][i])j++;if(j===n)return 0;if(j!==i){[M[j],M[i]]=[M[i],M[j]];out=neg(out)}let v=M[i][i],iv=inv(v);out=mul(out,v);for(let j=i+1;j<n;j++){if(!M[j][i])continue;let w=mul(M[j][i],iv);for(let k=i+1;k<n;k++)M[j][k]=sub(M[j][k],mul(w,M[i][k]));M[j][i]=0}}return out}
function res(a,b,n=a.length-1,m=b.length-1){if(a.length>n+1||b.length>m+1)throw Error("res deg");a=a.concat(Array(n+1-a.length).fill(0)).reverse();b=b.concat(Array(m+1-b.length).fill(0)).reverse();let M=[];for(let i=0;i<m;i++)M.push(Array(i).fill(0).concat(a,Array(m-1-i).fill(0)));for(let i=0;i<n;i++)M.push(Array(i).fill(0).concat(b,Array(n-1-i).fill(0)));return det(M)}
function interp(vals){let r=[0],base=[1],d=vals.slice();for(let i=0;i<vals.length;i++){r=pa(r,pscale(base,d[0]));d=d.slice(1).map((x,j)=>sub(x,d[j]));if(i+1<vals.length)base=pscale(pm(base,[ff(-i),1]),inv(ff(i+1)))}return r}
function f(x){return mul(pow(x,2),sub(2,x))}
function w(x){return div(mul(mul(pow(x,2),sub(x,1)),sub(mul(3,x),7)),3)}
function fixedWeight(Z,x){return inv(mul(mul(ff(42),mul(pow(x,2),pow(sub(1,x),2))),pow(mul(ff(132),pe(pd(Z),x)),2)))}
function need(x,m){if(!x)throw Error(m);return x}

function matmul(A,B){return A.map(r=>Array.from({length:B[0].length},(_,j)=>r.reduce((v,x,k)=>add(v,mul(x,B[k][j])),0)))}
function tr(A){return A[0].map((_,j)=>A.map(r=>r[j]))}
function eye(n){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)))}
function rref(A){A=A.map(r=>r.slice());let p=[],r=0,n=A.length,m=A[0].length;for(let j=0;j<m&&r<n;j++){let i=r;while(i<n&&!A[i][j])i++;if(i===n)continue;[A[r],A[i]]=[A[i],A[r]];let iv=inv(A[r][j]);A[r]=A[r].map(x=>mul(x,iv));for(let k=0;k<n;k++)if(k!==r&&A[k][j]){let c=A[k][j];A[k]=A[k].map((x,l)=>sub(x,mul(c,A[r][l])))}p.push(j);r++}return [A,p]}
function rank(A){return rref(A)[1].length}
function nullsp(A){let [R,p]=rref(A),m=A[0].length;return Array.from({length:m},(_,j)=>j).filter(j=>!p.includes(j)).map(j=>Array.from({length:m},(_,k)=>k===j?1:p.includes(k)?neg(R[p.indexOf(k)][j]):0))}
function minv(A){let n=A.length,[R,p]=rref(A.map((r,i)=>r.concat(eye(n)[i])));if(p.length!==n||p.some((j,i)=>j!==i))throw Error("matrix inverse");return R.map(r=>r.slice(n))}
function mv(A,x){return A.map(r=>r.reduce((s,a,j)=>add(s,mul(a,x[j])),0))}
function dot(a,b){return a.reduce((s,x,j)=>add(s,mul(x,b[j])),0)}
function Jp(p){return [0,...p.map((a,i)=>div(a,ff(i+1)))]}
function Jdag(p){let j=Jp(p);return ps([pe(j,1)],j)}
function inte(p,q){let v=pm(p,q);return v.reduce((s,x,j)=>add(s,div(x,ff(j+1))),0)}
function pad(p,n=6){return p.concat(Array(n-p.length).fill(0))}
function modelSpace(p,t,z,y,rev=false){
 if(!z||!y||z===1||z===2||y===1||y===2||z===y||!f(z)||!f(y))throw Error("distinct harmonic labels");
 let xx=[1,2,z,y],Vs=[1,ff(-4),f(z),f(y)],Ws=[0,0,w(z),w(y)];
 let R=xx.map((x,i)=>Array.from({length:3},(_,j)=>add(mul(Vs[i],pow(x,j)),mul(mul(3,Ws[i]),pow(2,j)))));
 let Ls=nullsp(tr(R));if(Ls.length!==1)throw Error("prefix model rank");
 let L=Ls[0], row=Array.from({length:6},(_,i)=>i?dot(L,xx.map(x=>pow(x,i))):0);
 let N=nullsp([[1,0,0,0,0,0],row])
 if(N.length!==4)throw Error("model dim")
 let model=N.map(x=>rev?pcomp(x,inv(t),neg(inv(t))):pcomp(x,0,inv(t)));
 let p0=ppow(pm([0,1],[neg(mul(2,t)),1]),2);if(rev)p0=pcomp(p0,1,neg(1));
 let pA=rev?Jdag(p0):Jp(p0),pC=pm([0,1],p0)
 let B=[p0,pA,pC];let r=rank(B.map(x=>pad(x)));if(r!==3)throw Error("seed rank");
 for(let v of model){if(rank(B.concat([v]).map(x=>pad(x)))>B.length){B.push(v);break}}
 if(B.length!==4||rank(B.concat(model).map(x=>pad(x)))!==4)throw Error("seed span");
 return B.map(trim)
}
function modelData(p,q,F,G,Pt,Pr,t,u,z,y,zb,yb,roots,fc,rc){
 let U=modelSpace(p,t,z,y),V=modelSpace(q,u,zb,yb,true);
 let G0=V.map(v=>U.map(u=>inte(v,u))),GA=V.map(v=>U.map(u=>inte(v,Jp(u)))),GC=V.map(v=>U.map(u=>inte(v,pm([0,1],u))));
 let gg=[det(G0),det(GA)];
 let obj={p,q,fc,rc,z,y,zb,yb,G0,GA,GC,gg,U,V};
 if(gg.every(x=>x)){let T=matmul(minv(G0),GA),S=matmul(minv(G0),GC);
 if(T.some((r,i)=>r[0]!==+(i===1))||S.some((r,i)=>r[0]!==+(i===2)))throw Error("exact first seed operators");
 if(GA[0].some((x,j)=>x!==G0[1][j])||GC[0].some((x,j)=>x!==G0[2][j]))throw Error("reverse seed operators")
 obj.T=T;obj.S=S
 }
 return obj;
}
function enumerate(pmod=491){
 init(pmod);let roots=[];for(let i=0;i<P;i++)if(pe([ff(-1),20,ff(-120),300,ff(-330),132],i)===0)roots.push(i)
 if(roots.join(",")!=="45,232,246,260,447")throw Error("fixed simple split");
 for(let x of roots)need(pe(pd([ff(-1),20,ff(-120),300,ff(-330),132]),x),"simple split derivative");
 let Z=pprod(roots),out=[];
 for(let p of roots)for(let q of roots){if(p===q)continue;
  let P0=pprod(roots.filter(x=>x!==p&&x!==q)),t=div(p,2),r=div(add(1,q),2),u=sub(1,r),Pt=pe(P0,t),Pr=pe(P0,r)
  let F=pmono(ps(P0,pscale([0,0,p,neg(1)],div(Pt,pow(t,3))))),G=pmono(ps(P0,pscale(pm(ppow([1,neg(1)],2),[neg(q),1]),div(Pr,pow(u,3)))))
  if(F.length!==4||G.length!==4)throw Error("harmonic degree");
  let fz=quadRoots(syn(F,t)).map(x=>div(x,t)),gz=quadRoots(syn(G,r)).map(x=>div(sub(1,x),u));
  let af=[[fz[0],fz[1],0],[fz[0],div(q,t),1],[fz[1],div(q,t),1]];
  let ar0=[[gz[0],gz[1],0],[gz[0],div(sub(1,p),u),1],[gz[1],div(sub(1,p),u),1]];
  for(let [z,y,fc] of af)for(let [zb,yb,rc] of ar0){
   try{out.push(modelData(p,q,F,G,Pt,Pr,t,u,z,y,zb,yb,roots,fc,rc))}
   catch(e){out.push({p,q,fc,rc,z,y,zb,yb,error:e.message})}
  }
 }
 return out
}

function mast(A,B){return A.map((r,i)=>r.map((x,j)=>add(x,B[i][j])))}
function msub(A,B){return A.map((r,i)=>r.map((x,j)=>sub(x,B[i][j])))}
function mscale(A,c){return A.map(r=>r.map(x=>mul(x,c)))}
function mpowers(A,n){let out=[eye(A.length)];while(out.length<=n)out.push(matmul(out.at(-1),A));return out}
function flatten(A){return A.flat()}
function matrixFromFlat(v,n,m){return Array.from({length:n},(_,i)=>v.slice(i*m,(i+1)*m))}
function charpol(A){let n=A.length;return interp(Array.from({length:n+1},(_,j)=>det(msub(mscale(eye(n),ff(j)),A))))}
function prefix(A,n){return A.slice(0,n).map(r=>r.slice(0,n))}
function exps(d){let out=[];for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)out.push([i,j,d-i-j]);return out}
function key(v){return v.join(",")}
function makePoly(da,db){return {da,db,cs:{}}}
function termadd(poly,a,b,c){let k=key(a)+";"+key(b);poly.cs[k]=add(poly.cs[k]||0,c)}
function mon(i,n=3){return Array.from({length:n},(_,j)=>+(i===j))}
function biLinear(A){let q=makePoly(1,1);for(let i=0;i<3;i++)for(let j=0;j<3;j++)termadd(q,mon(i),mon(j),A[i][j]);return q}
function madd(a,b){return a.map((x,i)=>x+b[i])}
function macaulay(polys,da,db,needDet=false){
 let A=exps(da),B=exps(db),keys=[];for(let a of A)for(let b of B)keys.push(key(a)+";"+key(b));let kmap=new Map(keys.map((k,i)=>[k,i]));
 let M=[];
 for(let f of polys)if(da>=f.da&&db>=f.db){let v=Object.entries(f.cs).filter(([k,c])=>c).map(([k,c])=>[...k.split(";").map(t=>t.split(",").map(Number)),c]);for(let a of exps(da-f.da))for(let b of exps(db-f.db)){
  let row=Array(keys.length).fill(0);for(let [u,vv,c] of v){let k=kmap.get(key(madd(a,u))+";"+key(madd(b,vv)));row[k]=c;}M.push(row)
 }}
 let r=rank(M);
 if(!needDet)return {r,n:keys.length,m:M.length};
 if(r===keys.length){let [_,inds]=rref(tr(M));return {r,n:keys.length,m:M.length,d:det(inds.map(i=>M[i]))}}
 return {r,n:keys.length,m:M.length,d:0}
}
function compSystem(o,keep=false){
 let {T,S,G0}=o,ell=G0[0],x0=[1,0,0,0],ch=charpol(T);if(ch.length!==5||ch[4]!==1)throw Error("charpol");
 let alpha=ch[3],m=ps(pm([neg(alpha),1],ch),[0,0,0,0,0,1]);if(m.length>4)throw Error("charpoly cancellation");
 let s=[];for(let k=0;k<4;k++){let v=m[3-k]||0;for(let j=0;j<k;j++)v=sub(v,mul(ch[4-k+j],s[j]));s.push(v)}
 for(let k=4;k<=6;k++)s.push(neg(dot(ch.slice(0,4),s.slice(k-4,k))));
 let HS=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>s[i+j])),hd=det(HS);need(hd,"fixed Hankel");
 let HI=minv(HS),TK=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>j===3?neg(ch[i]):+(i===j+1)));
 let AS=TK.map((r,i)=>r.concat(+(i===0))).concat([s.slice(0,4).concat(alpha)]),ap=mpowers(AS,5);
 if(ap[5].some(r=>r.some(x=>x))||rank(AS)!==4)throw Error("nilpotent companion");
 let Q=tr(ap.slice(0,5).map(A=>A.map(r=>r[4]))),QI=minv(Q);
 let basis=[],coords=[];
 for(let i=0;i<5;i++)for(let j=0;j<=i;j++){
  let E=Array.from({length:5},(_,k)=>Array.from({length:5},(_,l)=>+(k===i&&l===j)));
  let F=matmul(matmul(Q,E),QI);basis.push(F);coords.push(flatten(prefix(F,4)));
 }
 let M=tr(coords),piv=rref(tr(M))[1],rankpr=piv.length;
 if(rankpr!==13)throw Error("projection rank");
 let pc=rref(piv.map(i=>M[i]))[1],pd0=need(det(piv.map(i=>pc.map(j=>M[i][j]))),"rank thirteen minor");
 let NM=nullsp(tr(M));if(NM.length!==3)throw Error("projection annihilator");
 let BA=nullsp([ell]),BB=nullsp([x0]),Tp=mpowers(T,3);
 if(BA.length!==3||BB.length!==3)throw Error("projective dimension");
 let H=BA.map(x=>tr(Tp.map(A=>mv(A,x)))),L=BB.map(x=>Tp.map(A=>mv(tr(A),x))),HB=L.map(L0=>matmul(HI,L0));
 let bk=Array.from({length:4},(_,k)=>BA.map((a,i)=>BB.map((b,j)=>dot(b,mv(Tp[k],a)))));
 let sx=s.findIndex((y,i)=>i<4&&y);if(sx<0)throw Error("nilpotent moment seed");
 let polys=[];
 for(let k=0;k<4;k++)if(k!==sx)polys.push(biLinear(bk[k].map((r,i)=>r.map((x,j)=>sub(mul(s[sx],x),mul(s[k],bk[sx][i][j]))))));
 let xx=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>flatten(matmul(matmul(HB[j],S),H[i]))));
 for(let ni of NM)polys.push(biLinear(xx.map(r=>r.map(x=>dot(ni,x)))));
 let od={hd,pd0,alph:alpha,ch,s,rankpr};
 if(keep){od.polys=polys;od.TK=TK;od.AS=AS;od.Q=Q;od.NM=NM;od.BA=BA;od.BB=BB;od.H=H;od.HB=HB;od.xx=xx}
 return od;
}

let out=enumerate(491);
if(out.length!==180||out.some(o=>o.error))throw Error("harmonic component coverage");
let pr={G0:1,GA:1,Hankel:1,projection:1,Macaulay:1},counts=[0,0,0]
for(let o of out){
 let r=compSystem(o,true);
 if(r.polys.length!==6)throw Error("six bilinear equations");
 let c=macaulay(r.polys,2,2,true);
 if(c.r!==36||c.n!==36||c.m!==54||!c.d)throw Error("nonfull Macaulay matrix");
 counts[o.fc+o.rc]++;
 for(let [k,v] of Object.entries({G0:o.gg[0],GA:o.gg[1],Hankel:r.hd,projection:r.pd0,Macaulay:c.d}))pr[k]=mul(pr[k],need(v,"unit determinant"));
}
if(counts.join(",")!=="20,80,80")throw Error("cross counts");
console.log("split prime 491: 20 ordered distinct fixed pairs; 180 complete harmonic components");
console.log("zero/one/two early cross counts:",counts.join(","));
console.log("complete pairing, once-advanced pairing, Hankel, projection-minor, and Macaulay-minor products:",JSON.stringify(pr));
console.log("every 54 by 36 bidegree-(2,2) coefficient matrix has rank 36");
console.log("all two-ended harmonic five-site middle blocks excluded");
