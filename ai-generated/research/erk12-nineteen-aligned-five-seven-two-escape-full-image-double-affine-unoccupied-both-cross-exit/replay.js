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
function bzero(n){return Array.from({length:n},()=>[0])}
function badd(a,b){let n=Math.max(a.length,b.length),z=bzero(n);for(let i=0;i<n;i++)z[i]=pa(a[i]||[0],b[i]||[0]);while(z.length>1&&z.at(-1).every(x=>!x))z.pop();return z}
function bscale(a,p){return a.map(x=>pm(x,p))}
function bfrom(a){return a.map(x=>[x])}
function bmul(a,b){let z=bzero(a.length+b.length-1);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]=pa(z[i+j],pm(a[i],b[j]));while(z.length>1&&z.at(-1).every(x=>!x))z.pop();return z}
function bsyn(a,x){let q=bzero(a.length-1);q[q.length-1]=a.at(-1);for(let j=q.length-2;j>=0;j--)q[j]=pa(a[j+1],pscale(q[j+1],x));let r=pa(a[0],pscale(q[0],x));if(r.some(x=>x))throw Error("bivariate exact harmonic division");return q}
function bcomp(a,u,v){let r=[[0]],base=[[u],[v]];for(let i=a.length-1;i>=0;i--)r=badd(bmul(r,base),[a[i]]);return r}
function bevalEta(a,x){return a.map(p=>pe(p,x))}

function bothAffine(p,q,roots,z,w0,F,G,P0,Z,t,r,u,Pt,Pr,verbose=false){
 let Pp=pe(P0,p),Pq=pe(P0,q),wp=fixedWeight(Z,p),wq=fixedWeight(Z,q)
 let Hknown=pm(syn(F,z),syn(G,w0)),Rf=syn(F,t),Rr=syn(G,r),y=sub(neg(Rf[1]),z),yr=sub(neg(Rr[1]),w0)
 let Y=div(y,t),Yb=div(sub(1,yr),u),s=div(q,t),sb=div(sub(1,p),u),Vq=f(s),Vp=f(sb),Wq=w(s),Wp=w(sb)
 let Cp=mul(Pr,Vp),Cq=mul(Pt,Vq)
 let Up=div(mul(mul(4,pow(Pt,2)),mul(Pp,wp)),3),Uq=div(mul(mul(4,pow(Pr,2)),mul(Pq,wq)),3)
 let rho=div(mul(mul(u,Up),Cp),mul(mul(t,Uq),Cq)),D=div(mul(mul(Up,Cp),sub(q,p)),t)
 let Hf=pscale(pcomp(P0,0,t),inv(Pt)),Hb=pscale(pcomp(P0,1,neg(u)),inv(Pr))
 function fits(H,Y,s,V,W){let xs=[1,Y,2,s];let h=div(mul(sub(Y,1),sub(mul(3,Y),7)),mul(3,sub(2,Y)));return [lagrange(xs,[0,0,add(pe(H,2),4),sub(pe(H,s),V)]),lagrange(xs,[0,h,0,div(W,V)]),pprod(xs)]}
 let [N0,N1,L4]=fits(Hf,Y,s,Vq,Wq),[M0,M1,Lr]=fits(Hb,Yb,sb,Vp,Wp)
 let n1=N1[3]||0,m1=M1[3]||0
 let A=div(mul(Pt,n1),pow(t,4)),B=div(mul(mul(Pr,rho),m1),pow(u,4))
 let e=[0,inv(t)],eb=[inv(u),neg(inv(u))]
 let Un=ps(pscale(pcomp(N0,e[0],e[1]),Pt),pscale(pcomp(M0,eb[0],eb[1]),Pr))
 let hp=pprod([p,q]),D2=ps(pscale(pprod([t,y]),A),pscale(pprod([r,yr]),B)),Vd=pm(hp,D2)
 need(res(Un,D2,3,2),"shared numerator and quadratic denominator coprime")
 let Af=pscale(pcomp(N0,e[0],e[1]),Pt),Ar=pscale(pcomp(M0,eb[0],eb[1]),Pr)
 let hf=pprod([t,y]),hr=pprod([r,yr])
 let LA=exactDiv(Af,hf,"forward constant numerator factor"),LB=exactDiv(Ar,hr,"reflected constant numerator factor")
 if(LA.length!==2||LB.length!==2)throw Error("constant numerator linear leaders")
 let Ne=ps(pm(Af,D2),pm(pscale(Un,A),hf))
 let Ner=ps(pm(Ar,D2),pm(pscale(Un,B),hr))
 if(ps(Ne,Ner).some(x=>x))throw Error("shared numerator reconstruction")
 let Ltail=exactDiv(Ne,Hknown,"known-harmonic pole numerator content")
 if(Ltail.length!==2)throw Error("pole numerator tail leader")
 let g0fac=pm(pm(hp,P0),Ltail)
 need(res(Un,g0fac,3,6),"homogeneous U and evaluation factor coprime")
 let xi=roots.find(x=>x!==p&&x!==q),nu0=neg(mul(mul(mul(fixedWeight(Z,xi),pe(pd(Z),xi)),mul(pe(F,xi),pe(G,xi))),pe(pd(P0),xi)))
 let R2p=pprod([z,w0]),R2der=pm(R2p,pd(P0)),g0=ps(pm([0,1],R2der),pscale(pm([0,0,1],P0),3)),g1=pscale(R2der,neg(1))
 let g=bzero(Math.max(g0.length,g1.length));for(let i=0;i<g.length;i++)g[i]=trim([g0[i]||0,g1[i]||0])
 function tx(x,Px,Pbase,Cross,ex,omega){let aa=neg(mul(4,Pbase)),d=div(mul(mul(mul(omega,aa),Cross),ex),mul(sub(Px,aa),sub(Px,Cross))),C=mul(pe(pd(Z),x),pe(Hknown,x))
  let Ax=div(nu0,mul(d,C)),B=neg(div(mul(nu0,ex),mul(mul(d,C),Px)))
  let Lx=ps(pscale([x,neg(1)],B),pscale([pe(g0,x),pe(g1,x)],inv(Px)))
  return [Ax,Lx]
 }
 let ep=neg(div(Pt,mul(3,t))),eq=div(mul(Pr,rho),mul(3,u))
 let [Ap,Lp]=tx(p,Pp,Pt,Cp,ep,wp),[Aq,Lq]=tx(q,Pq,Pr,Cq,eq,wq)
 let Ai=lagrange([p,q],[Ap,Aq])
 let ctest=exactDiv(pa(pscale(pm(LA,LB),nu0),pscale(Ai,D)),hp,"fixed two-host identity")
 if(ctest.length!==1)throw Error("two-host identity degree")
 let Li=[pa(pscale(Lp,div(neg(q),sub(p,q))),pscale(Lq,div(neg(p),sub(q,p)))),pa(pscale(Lp,inv(sub(p,q))),pscale(Lq,inv(sub(q,p))))]
 let kern=badd(bscale(bfrom(Ai),Vd),bscale(Li,Un))
 let Khn=badd(bscale(g,Un),bmul(bfrom(P0),kern))
 let Leta=pa(Li[0],pm([0,1],Li[1]))
 let Jeta=pa(pa(pscale(pm(Un,[0,0,1]),ff(-3)),pm(Vd,Ai)),pm(Un,Leta))
 let J2=exactDiv(Jeta,hp,"two-host exact eta factor")
 let K0=pa(pscale(pm(Hknown,pm(Ltail,Ltail)),nu0),pscale(pm(J2,D2),D))
 let J=badd(bscale(bfrom(Z),K0),bscale(Khn,pscale(D2,neg(D))))
 // Exact fixed-coefficient divisibility and bivariate K construction
 function Kpol(H,N0,N1,L4,Y,e,scaleA,u0,v0){
  let base=pa(pm(H,[ff(-14),3,3]),[0,0,0,20,ff(-15),3]),comb=pa(base,pscale(pm(H,N1),12))
  let term=badd(bmul([pscale(e,neg(1)),[1]],bfrom(comb)),
                bfrom(pscale(pm(H,L4),neg(mul(12,N1[3]||0)))))
  let Kn=badd(bscale(bfrom(pscale(pm(H,N0),12)),Vd),bscale(term,pscale(Un,scaleA)))
  if(Kn.length>7)throw Error("K degree")
  Kn=bsyn(bsyn(Kn,1),Y)
  return bcomp(Kn,u0,v0)
 }
 let Kf=Kpol(Hf,N0,N1,L4,Y,e,1,0,inv(t)),Kr=Kpol(Hb,M0,M1,Lr,Yb,eb,rho,inv(u),neg(inv(u)))
 let dj=Math.max(...J.map(x=>x.length-1)),dk=Math.max(...Kf.concat(Kr).map(x=>x.length-1)),cap=44
 if(J.length>6||Kf.length>5||Kr.length>5||dj>6||dk>4)throw Error("degree caps")
 let vf=Array.from({length:cap+1},(_,i)=>res(bevalEta(J,i),bevalEta(Kf,i),5,4))
 let vr=Array.from({length:cap+1},(_,i)=>res(bevalEta(J,i),bevalEta(Kr,i),5,4))
 let rf=interp(vf),rr=interp(vr)
 for(let i=0;i<=cap;i++)if(pe(rf,i)!==vf[i]||pe(rr,i)!==vr[i])throw Error("interpolation")
 let forced=pm(g0fac,ppow(Un,4))
 let ffq=exactDiv(rf,forced,"forward exact forced factors"),rrq=exactDiv(rr,forced,"reflected exact forced factors")
 if(ffq.length>27||rrq.length>27)throw Error("homogeneous quotient degree bound")
 let final=need(res(ffq,rrq,26,26),"reduced homogeneous resultants")
 return {kind:"done",cap,rfdeg:rf.length-1,rrdeg:rr.length-1,qfdeg:ffq.length-1,qrdeg:rrq.length-1,final,guard1:res(Un,D2,3,2),guard2:res(Un,g0fac,3,6),LA:LA[1],LB:LB[1],tail:Ltail[1]}
}
function scan(pmod,limit=100){init(pmod);let roots=[];for(let i=0;i<P;i++)if(pe([ff(-1),20,ff(-120),300,ff(-330),132],i)===0)roots.push(i)
 if(roots.join(",")!=="45,232,246,260,447")throw Error("fixed split "+roots)
 for(let x of roots)need(pe(pd([ff(-1),20,ff(-120),300,ff(-330),132]),x),"simple fixed split")
 let Z=pprod(roots),out=[],n=0
 for(let p of roots)for(let q of roots){if(p===q)continue;
  let P0=pprod(roots.filter(x=>x!==p&&x!==q)),t=div(p,2),r=div(add(1,q),2),u=sub(1,r),Pt=pe(P0,t),Pr=pe(P0,r)
  try {
   let F=pmono(ps(P0,pscale([0,0,p,neg(1)],div(Pt,pow(t,3))))),G=pmono(ps(P0,pscale(pm(ppow([1,neg(1)],2),[neg(q),1]),div(Pr,pow(u,3)))))
   if(F.length!==4||G.length!==4)throw Error("harmonic degree")
   let zs=quadRoots(syn(F,t)),ws=quadRoots(syn(G,r))
   for(let z of zs)for(let w0 of ws){if(n++>=limit)return out;
    try {let o=bothAffine(p,q,roots,z,w0,F,G,P0,Z,t,r,u,Pt,Pr);out.push({p,q,z,w:w0,...o})}
    catch(e){out.push({p,q,z,w:w0,kind:"err",error:e.message})}
   }
  } catch(e){out.push({p,q,kind:"pairerr",error:e.message})}
 }
 return out
}

let out=scan(491);
if(out.length!==80||out.some(o=>o.kind!=="done"))throw Error(JSON.stringify(out.filter(o=>o.kind!=="done")));
let pr={final:1,guard1:1,guard2:1,LA:1,LB:1,tail:1},degCounts={};
for(let o of out){
 for(let k of Object.keys(pr))pr[k]=mul(pr[k],need(o[k],"positive product "+k));
 let s=o.qfdeg+"/"+o.qrdeg;degCounts[s]=(degCounts[s]||0)+1;
}
if(JSON.stringify(pr)!==JSON.stringify({final:162,guard1:10,guard2:240,LA:203,LB:203,tail:372}))
 throw Error("unexpected complete products "+JSON.stringify(pr));
if(degCounts["26/26"]!==78||degCounts["25/26"]!==1||degCounts["26/25"]!==1)throw Error("quotient degrees");
console.log("split prime 491: 20 ordered pairs, both omitted quadratic roots in GF(491^2), 80 components");
console.log("shared numerator coprimality products U/D2 and U/g0:",pr.guard1,pr.guard2);
console.log("forward/reflected linear numerator leaders and pole-tail leader products:",pr.LA,pr.LB,pr.tail);
console.log("proved degree-44 directional determinants: 45 exact evaluations each");
console.log("exact homogeneous factor degree 18; quotient degree pairs 26/26: 78, 25/26: 1, 26/25: 1");
console.log("complete homogeneous degree-26 resultant product:",pr.final);
console.log("unoccupied affine pole, both early cross hosts: excluded");
