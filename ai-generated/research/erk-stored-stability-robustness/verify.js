// Exact arithmetic, dependency-free ES2020.
function check(x,msg){if(!x)throw Error(msg||"assertion failed");}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
function q(a,b=1n){if(Array.isArray(a))return a;a=BigInt(a);b=BigInt(b);check(b!==0n,"division");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const qa=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),qn=a=>q(-a[0],a[1]),qs=(a,b)=>qa(a,qn(b)),qm=(a,b)=>q(a[0]*b[0],a[1]*b[1]),qd=(a,b)=>q(a[0]*b[1],a[1]*b[0]),qe=(a,b)=>a[0]===b[0]&&a[1]===b[1],qc=(a,b)=>{const t=a[0]*b[1]-b[0]*a[1];return t<0n?-1:t>0n?1:0;},qab=a=>a[0]<0n?qn(a):a;
const Q={z:q(0),o:q(1),from:q,a:qa,n:qn,m:qm,inv:x=>qd(q(1),x),eq:qe};
function prime(p){const from=x=>((Number(x)%p)+p)%p;return{z:0,o:1,from,a:(a,b)=>from(a+b),n:a=>from(-a),m:(a,b)=>from(a*b),inv:a=>{for(let b=1;b<p;b++)if(from(a*b)===1)return b;throw Error("noninvertible");},eq:(a,b)=>a===b};}
function sum(F,arr){return arr.reduce((a,b)=>F.a(a,b),F.z);}
function dot(F,a,b){return sum(F,a.map((x,i)=>F.m(x,b[i])));}
function mv(F,A,v){return A.map(r=>dot(F,r,v));}
function had(F,a,b){return a.map((x,i)=>F.m(x,b[i]));}
function zeros(F,n,m=n){return Array.from({length:n},()=>Array(m).fill(F.z));}
class Basis{
 constructor(F,n){this.F=F;this.n=n;this.b=[];this.p=[];}
 red(vec){let v=vec.slice(),F=this.F;for(let k=0;k<this.b.length;k++){const x=v[this.p[k]];if(!F.eq(x,F.z))v=v.map((z,i)=>F.a(z,F.n(F.m(x,this.b[k][i]))));}return v;}
 add(vec){let v=this.red(vec),F=this.F;const p=v.findIndex(x=>!F.eq(x,F.z));if(p<0)return false;const inv=F.inv(v[p]);v=v.map(x=>F.m(x,inv));this.b.push(v);this.p.push(p);return true;}
 contains(v){return this.red(v).every(x=>this.F.eq(x,this.F.z));}
}
let seed=20261207;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}

// Q-valued complex arithmetic.
const CZ=[q(0),q(0)],CO=[q(1),q(0)],zz=x=>[x,q(0)],ca=(a,b)=>[qa(a[0],b[0]),qa(a[1],b[1])],cn=a=>[qn(a[0]),qn(a[1])],cs=(a,b)=>ca(a,cn(b)),cm=(a,b)=>[qs(qm(a[0],b[0]),qm(a[1],b[1])),qa(qm(a[0],b[1]),qm(a[1],b[0]))],scale=(a,b)=>[qm(a[0],b),qm(a[1],b)],norm=a=>qa(qm(a[0],a[0]),qm(a[1],a[1])),ce=(a,b)=>qe(a[0],b[0])&&qe(a[1],b[1]),cd=(a,b)=>scale(cm(a,[b[0],qn(b[1])]),qd(q(1),norm(b)));
const csum=a=>a.reduce(ca,CZ),qqsum=a=>a.reduce(qa,q(0)),pow=(x,n)=>{let a=q(1);for(let j=0;j<n;j++)a=qm(a,x);return a;};
function matrix(rows){const n=rows.length;return rows.map(r=>Array.from({length:n},(_,j)=>r[j]??q(0)));}
function coeff(A,b){let v=Array(b.length).fill(q(1)),c=[q(1)];for(let k=0;k<b.length;k++){c.push(dot(Q,b,v));v=mv(Q,A,v);}return c;}
function evalC(c,z){let r=CZ;for(let j=c.length-1;j>=0;j--)r=ca(cm(r,z),zz(c[j]));return r;}
function resolvent(A,b,z){const s=b.length,L=Array.from({length:s},()=>Array(s).fill(CZ)),P=Array(s).fill(CZ),Qb=Array(s).fill(CZ);
 for(let i=0;i<s;i++){L[i][i]=CO;for(let j=0;j<i;j++)L[i][j]=cm(z,csum(Array.from({length:i-j},(_,k)=>scale(L[j+k][j],A[i][j+k]))));P[i]=csum(L[i]);}
 for(let i=0;i<s;i++)Qb[i]=csum(L.map((r,j)=>scale(r[i],b[j])));
 return{L,P,Qb,R:ca(CO,cm(z,csum(P.map((r,i)=>scale(r,b[i])))))};
}
function varRec(A,b,z,e){const{L,P,Qb,R}=resolvent(A,b,z),s=b.length,z2=norm(z),e2=pow(e,2),v=[],m=[];for(let i=0;i<s;i++){v.push(qm(qm(e2,z2),qqsum(Array.from({length:i},(_,j)=>qm(pow(A[i][j],2),m[j])))));m.push(qa(norm(P[i]),qqsum(Array.from({length:i+1},(_,j)=>qm(norm(L[i][j]),v[j])))));}
 return qa(norm(R),qm(z2,qa(qqsum(v.map((x,i)=>qm(x,norm(Qb[i])))),qm(e2,qqsum(m.map((x,i)=>qm(pow(b[i],2),x)))))));
}
function vars(A,b){const d=[];b.forEach((x,i)=>{if(x[0])d.push([i,-1,x]);});A.forEach((r,i)=>r.forEach((x,j)=>{if(j<i&&x[0])d.push([i,j,x]);}));return d;}
function modify(A,b,d,mult){A=A.map(r=>r.slice());b=b.slice();d.forEach(([i,j,x],k)=>{const a=qm(x,mult[k]);if(j<0)b[i]=a;else A[i][j]=a;});return{A,b};}
function corners(A,b,z,e,full=false){const d=vars(A,b),n=1<<d.length;let mean=CZ,E=q(0),max=q(0),images=[];for(let mask=0;mask<n;mask++){
 const m=modify(A,b,d,d.map((_,j)=>qa(q(1),(mask>>j)&1?e:qn(e)))),R=evalC(coeff(m.A,m.b),z),v=norm(R);mean=ca(mean,R);E=qa(E,v);if(qc(v,max)>0)max=v;if(full)images.push(R);receipt.corners++;}
 return{mean:scale(mean,q(1,n)),E:qd(E,q(n)),max,images,d};}
function paths(A,b,z,d){const s=b.length,out=[];function bit(i,j){return 1<<d.findIndex(v=>v[0]===i&&v[1]===j);}
 function extend(i,mask,val){out.push([mask,val]);for(let j=0;j<i;j++)if(A[i][j][0])extend(j,mask|bit(i,j),cm(val,scale(z,A[i][j])));}
 for(let i=0;i<s;i++)if(b[i][0])extend(i,bit(i,-1),scale(z,b[i]));return out;}
function checkVariance(A,b,z,e){const C=corners(A,b,z,e,true),R=evalC(coeff(A,b),z),d=C.d,DX=Array(1<<d.length).fill(CZ);
 check(ce(C.mean,R),"corner mean");check(qe(C.E,varRec(A,b,z,e)),"moment recurrence");
 for(const [mask,val] of paths(A,b,z,d))for(let sub=mask;sub;sub=(sub-1)&mask)DX[sub]=ca(DX[sub],val);
 let E=norm(R);for(let u=1;u<DX.length;u++){const m=u.toString(2).replaceAll("0","").length;E=qa(E,qm(pow(e,2*m),norm(DX[u])));}
 check(qe(E,C.E),"Walsh derivative moment");
 const L=resolvent(A,b,z);d.forEach(([i,j,x],k)=>{const g=j<0?scale(cm(z,L.P[i]),x):scale(cm(cm(cm(z,z),L.Qb[i]),L.P[j]),x);check(ce(DX[1<<k],g),"path derivative");receipt.derivatives++;});
 // Independent interior and corner interpolation.
 const theta=d.map((_,j)=>q((j%5)-2,3)),m=modify(A,b,d,theta.map(t=>qa(q(1),qm(e,t)))),actual=evalC(coeff(m.A,m.b),z);
 let average=CZ;for(let mask=0;mask<C.images.length;mask++){let w=q(1);for(let j=0;j<d.length;j++)w=qm(w,qd(qa(q(1),(mask>>j)&1?theta[j]:qn(theta[j])),q(2)));average=ca(average,scale(C.images[mask],w));}
 check(ce(actual,average)&&qc(norm(actual),C.max)<=0,"corner convexity");receipt.moments++;
}
function iq(c){const a=Array(2*c.length-1).fill(q(0));for(let j=0;j<c.length;j++)for(let l=0;l<c.length;l++)if((j+l)%2===0){const sign=((j+l)/2+l)%2?-1:1;a[j+l]=qa(a[j+l],qm(q(sign),qm(c[j],c[l])));}a[0]=qs(a[0],q(1));return a;}
function rk4(){return{A:matrix([[],[q(1,2)],[q(0),q(1,2)],[q(0),q(0),q(1)]]),b:[q(1,6),q(1,3),q(1,3),q(1,6)]};}
function rne(x,bits){check(x[0]>0n,"positive rounding test");let k=x[0].toString(2).length-x[1].toString(2).length;function p2(e){return e>=0?q(1n<<BigInt(e)):q(1,1n<<BigInt(-e));}
 while(qc(x,p2(k))<0)k--;while(qc(x,p2(k+1))>=0)k++;const step=p2(k-bits+1),v=qd(x,step),a=v[0]/v[1],rem=v[0]%v[1];return qm(q(2n*rem>v[1]||(2n*rem===v[1]&&(a%2n))?a+1n:a),step);}
const p2=e=>e>=0?q(1n<<BigInt(e)):q(1,1n<<BigInt(-e));
function maxQ(A,b,z,e){return qs(corners(A,b,z,e).max,q(1));}
const receipt={moments:0,corners:0,derivatives:0,curvature:0,rounds:0,rneGap:0,boxGap:0,contact:0,order2:0,midpoint:0,fixedClocks:0};
for(let k=0;k<15;k++){const s=2+k%3,A=zeros(Q,s),b=Array.from({length:s},()=>q(rnd(7)-3,1+rnd(4)));for(let i=1;i<s;i++)for(let j=0;j<i;j++)A[i][j]=q(rnd(7)-3,1+rnd(4));checkVariance(A,b,[q(rnd(5)-3,3),q(1+rnd(3),4)],q(1,5));}
const {A,b}=rk4(),c=coeff(A,b),def=iq(c);check(qe(def[2],q(0))&&qe(def[4],q(0))&&qe(def[6],q(-1,72))&&qe(def[8],q(1,576)),"RK4 imaginary defect");checkVariance(A,b,[q(-1,2),q(3,4)],q(1,8));
const clock=mv(Q,A,Array(4).fill(q(1))),d=vars(A,b),gs=d.map(([i,j,x])=>j<0?qm(q(2),qm(b[i],qs(q(1),clock[i]))):qm(q(-2),qm(b[i],x)));
check(qe(qqsum(gs.map(qab)),q(2)),"G=2");d.forEach((_,k)=>{let p=modify(A,b,d,d.map((_,j)=>q(j===k?3:2,2))),m=modify(A,b,d,d.map((_,j)=>q(j===k?1:2,2)));check(qe(qs(iq(coeff(p.A,p.b))[2],iq(coeff(m.A,m.b))[2]),gs[k]),"curvature derivative");receipt.curvature++;});
for(let bits=1;bits<=256;bits++){const l=qa(q(1),qm(q(bits%2?-1:1),p2(-bits-1))),w=b.map(x=>rne(x,bits));for(let i=0;i<4;i++)check(qe(w[i],qm(l,b[i])),"RNE parity");let f=iq(coeff(A,w));check(qe(f[2],qm(l,qs(l,q(1)))),"stored y2");receipt.rounds+=5;
 if(bits%4===0&&bits>=24&&bits<=80){const n=bits/4,lo=qm(q(244,100),p2(-n)),hi=qm(q(246,100),p2(-n));check(qc(qs(norm(evalC(coeff(A,w),[q(0),lo])),q(1)),q(0))>0&&qc(qs(norm(evalC(coeff(A,w),[q(0),hi])),q(1)),q(0))<0,"RNE gap bracket");receipt.rneGap+=2;}
}
// Robust full box gap and R(-x) tangential first contact.
for(let n=6;n<=12;n++){const e=p2(-4*n),lo=qm(q(345,100),p2(-n)),hi=qm(q(348,100),p2(-n));check(qc(maxQ(A,b,[q(0),lo],e),q(0))>0&&qc(maxQ(A,b,[q(0),hi],e),q(0))<0,"full gap bracket");receipt.boxGap+=2;}
{
 const B=matrix([[],[q(1)],[q(0),q(1)],[q(0),q(0),q(1)]]),w=[q(1,2),q(5,2),q(-1,2),q(-3,2)],cc=coeff(B,w);[q(1),q(1),q(1,2),q(-2),q(-3,2)].forEach((v,i)=>check(qe(cc[i],v),"contact poly"));
 const D=vars(B,w),L=resolvent(B,w,zz(q(-1)));check(qe(L.R[0],q(1)),"contact R");check(qe(qqsum(D.map(([i,j,x])=>qab(j<0?qm(x,qn(L.P[i][0])):qm(x,qm(L.Qb[i][0],L.P[j][0]))))),q(4)),"contact K");
 for(const n of [128,256,512,1024,2048]){const e=q(1,n*n),near=qs(q(1),q(125,100*n)),far=qs(q(1),q(128,100*n));check(qc(maxQ(B,w,zz(qn(near)),e),q(0))>0&&qc(maxQ(B,w,zz(qn(far)),e),q(0))<0,"contact bracket");receipt.contact+=2;}
}
for(const a of [q(-3),q(-1,4),q(1,20),q(1,4),q(1,2),q(2,3),q(1),q(2),q(5)])for(const e of [q(1,100),q(1,10),q(1,3),q(3,4)]){
 const b2=qd(q(1),qm(q(2),a)),b1=qs(q(1),b2),positive1=qc(b1,q(0))>=0,nom=qa(q(1),qm(e,positive1?qs(b2,b1):qs(b1,b2))),den=positive1?pow(qa(q(1),e),2):qs(q(1),pow(e,2)),r=qc(nom,q(0))>0?qd(nom,den):q(0),l=qs(q(1),e),u=qa(q(1),e);
 let min=null,cmin=null;for(const u1 of [l,u])for(const u2 of [l,u])for(const v of [l,u]){const B1=qa(qm(b1,u1),qm(b2,u2)),B2=qm(q(1,2),qm(u2,v)),rr=qd(B1,qm(q(2),B2));if(min===null||qc(rr,min)<0){min=rr;cmin=[B1,B2];}
 const disk=[qa(qs(q(1),qm(B1,r)),qm(B2,pow(r,2))),qm(r,qs(B1,qm(q(2),qm(B2,r)))),qm(B2,pow(r,2))];check(disk.every(x=>qc(x,q(0))>=0)&&qe(qqsum(disk),q(1)),"quadratic disk coefficients");receipt.order2++;}
 check(qe(r,qc(min,q(0))>0?min:q(0)),"quadratic exact radius");const x=qm(q(2),qa(r,q(1,100000))),f=qa(qs(q(1),qm(cmin[0],x)),qm(cmin[1],pow(x,2)));check(qc(f,q(1))>0,"quadratic adverse beyond radius");
}
for(const e of [q(1,8),q(1,3),q(3,4)])for(let i=-8;i<=2;i++)for(let j=-4;j<=4;j++){const z=[q(i,2),q(j,3)],l=qs(q(1),e),u=qa(q(1),e);let stable=true;for(const a0 of [l,u])for(const b0 of [l,u]){const a=qm(q(1,2),a0),b=b0,N=ca(CO,scale(z,qs(b,a))),D=cs(CO,scale(z,a)),ineq=qa(qm(q(2),z[0]),qm(qs(b,qm(q(2),a)),norm(z)));check((qc(norm(N),norm(D))<=0)===(qc(ineq,q(0))<=0),"implicit midpoint inequality");if(qc(ineq,q(0))>0)stable=false;}
 check(stable===(qc(qa(qm(q(2),z[0]),qm(qm(q(2),e),norm(z))),q(0))<=0),"midpoint exact disk");receipt.midpoint++;}
for(const n of [4,8,16,32,64,128,256]){const M=q(n*n),B=matrix([[],[q(1,2)],[qs(q(1,2),M),M],[qs(qm(q(2),M),q(1)),qs(qs(q(2),qm(q(2),M)),qd(q(1),qm(q(2),M))),qd(q(1),qm(q(2),M))]]),w=b.slice(),cc=coeff(B,w),C=mv(Q,B,Array(4).fill(q(1))),D=mv(Q,B,C);check(cc.every((x,i)=>qe(x,c[i])),"fixed polynomial");check(qe(dot(Q,w,C.map(x=>pow(x,2))),q(1,3)),"order3 bush");check(qe(dot(Q,w,had(Q,C,D)),qs(q(1,6),qd(M,q(12)))),"not order4");
 const e=q(1,4),dx=qm(e,qs(M,q(1,2))),B0=B.map(r=>r.slice());B0[2][0]=qa(B0[2][0],dx);B0[2][1]=qs(B0[2][1],dx);const cc0=coeff(B0,w);check(mv(Q,B0,Array(4).fill(q(1))).every((x,i)=>qe(x,C[i])),"fixed clocks");check(qe(cc0[3],qs(q(1,6),qd(dx,q(6)))),"cubic drift");check(qe(cc0[4],qd(qs(q(1),qd(dx,M)),q(24))),"quartic drift");if(n>=8)check(qc(evalC(cc0,zz(q(-6,n)))[0],q(1))>0,"small adverse point");receipt.fixedClocks++;}

// Boundary normalization: exact symmetric-polynomial reduction on rational circle points.
function pa(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>qa(a[i]??q(0),b[i]??q(0)));}
function ps(a,x,shift=0){return Array(shift).fill(q(0)).concat(a.map(v=>qm(v,x)));}
function pe(a,x){let y=q(0);for(let i=a.length-1;i>=0;i--)y=qa(qm(y,x),a[i]);return y;}
function tangentF(c,r){let L=[[q(2)],[q(0),q(-1)]],g=[q(-1)];for(let j=2;j<c.length;j++)L.push(ps(pa(L[j-1],L[j-2]),q(-1),1));
 for(let i=0;i<c.length;i++){g=pa(g,ps([q(1)],qm(pow(c[i],2),pow(r,2*i)),i));for(let j=0;j<i;j++)g=pa(g,ps(L[i-j],qm(qm(c[i],c[j]),pow(r,i+j)),j));}
 check(qe(g[0],q(0)),"boundary factor");const F=g.slice(1),B1=c[1]??q(0),B2=c[2]??q(0);const target=qa(qn(qm(r,B1)),qm(pow(r,2),qs(pow(B1,2),qm(q(2),B2))));check(qe(F[0],target),"boundary origin");return F;
}
receipt.tangentBoundary=0;receipt.tangentOrigin=0;
for(let k=0;k<12;k++){const s=2+k%3,A=zeros(Q,s),b=Array.from({length:s},()=>q(rnd(7)-3,1+rnd(4)));for(let i=1;i<s;i++)for(let j=0;j<i;j++)A[i][j]=q(rnd(7)-3,1+rnd(4));const c=coeff(A,b),r=q(1+rnd(5),1+rnd(5)),F=tangentF(c,r);for(let j=1;j<=9;j++){const t=q(j-5,3),den=qa(q(1),pow(t,2)),w=[qd(qm(q(-2),pow(t,2)),den),qd(qm(q(2),t),den)],u=norm(w);check(qe(qm(u,pe(F,u)),qs(norm(evalC(c,scale(w,r))),q(1))),"boundary polynomial");receipt.tangentBoundary++;}}
{
 const A=matrix([[],[q(1)]]),b=[q(3,2),q(-1,2)],r=q(1,2),F=tangentF(coeff(A,b),r),d=vars(A,b);
 check(qe(F[0],q(0))&&qe(F[1],q(-3,64)),"sole origin contact");
 let H=q(0);d.forEach((_,k)=>{const p=modify(A,b,d,d.map((_,j)=>q(j===k?3:2,2))),m=modify(A,b,d,d.map((_,j)=>q(j===k?1:2,2)));const D=qs(tangentF(coeff(p.A,p.b),r)[0],tangentF(coeff(m.A,m.b),r)[0]);H=qa(H,qab(D));receipt.tangentOrigin++;});check(qe(H,q(1,2)),"origin derivative");
}


{
 const e=q(1,1n<<25n),l=qa(q(1),e);
 const f=t=>qm(l,qa(qm(e,qm(t,qs(q(1),qd(t,q(12))))),qm(l,qd(qm(qm(qm(t,t),t),qs(t,q(8))),q(576)))));
 const fp=t=>qm(l,qa(qm(e,qs(q(1),qd(t,q(6)))),qm(l,qd(qm(qm(t,t),qs(t,q(6))),q(144)))));
 const lo=q(8456,10000000),hi=q(8459,10000000),mid=q(8457,10000000);
 check(qc(fp(lo),q(0))>0&&qc(fp(hi),q(0))<0,"binary32 peak bracket");
 const lower=f(mid),upper=qa(f(lo),qm(fp(lo),qs(hi,lo))),gapL=q(3827,100000),gapU=q(3829,100000);
 check(qc(f(pow(gapL,2)),q(0))>0&&qc(f(pow(gapU,2)),q(0))<0,"binary32 gap bracket");
 const lowAmp=q(839,100000000000000n),highAmp=q(842,100000000000000n);
 check(qc(lower,qs(pow(qa(q(1),lowAmp),2),q(1)))>0&&qc(upper,qs(pow(qa(q(1),highAmp),2),q(1)))<0,"binary32 peak excess");
 receipt.binary32Gap=["0.03827","0.03829"];receipt.binary32Peak=["8.39e-12","8.42e-12"];
}

console.log(JSON.stringify(receipt,null,2));
