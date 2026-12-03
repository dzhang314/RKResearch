"""Independent real repeated-contact checks and original paid/unpaid marked trees."""
from math import comb
from dep import tab,bd,val,dot,graft,multi,phi_stage,phi_vec,density,key
from exact_eh import read

tab.read=read
Z,O=bd.Z,bd.O
def run(name,make,phi):
    A,b,(D,Q,old,mu,U,LP,raw,lam,V,Uv,N,d)=tab.build()
    p=phi(A)
    T=make(11)
    n0=0;nn=0;nH=0;badX=[];badY=[];ofs=[]
    zr=tab.zr
    def e(t):return dot(b,p(t))-O/density(t)
    def mr(t,n,h=False):
        return sum((-1)**j*comb(n,j)*e(tuple(sorted(((t,)if h else t)+((),)*j)))for j in range(n+1))
    for n in range(1,12):
        for t in T[n]:
            w=p(t)
            if n<=10:zr(e(t));nn+=1
            elif 0 not in e(t):ofs.append((key(t),e(t)))
            if n>8:continue
            z=[dot(r,w[:15])for r in D]
            a=w[15]-w[8]
            f=[w[15+i]-val(z,x)for i,x in enumerate(raw)]
            zr(a-f[0]);zr(f[2])
            if n<=6:zr(a)
            if n==7:
                zr(a+U["visible"][0]*z[8])
                if 0 not in a:nH+=1
                rd=mr(t,3,True)-mr(t,4)/4
                zr(rd+U["d3"][0]*U["visible"][0]*z[8]+
                   U["d3"][1]*U["visible"][1]*z[8]+13*U["eps"][0]*z[8]/36)
                if 0 not in rd:badY.append((key(t),rd))
            zr(dot(U["d2"],f[:2]))
            zr(mr(t,2,True)-mr(t,3)/3)
            if n==8:
                u=(t,);rw=mr(u,1,True)-mr(u,2)/2
                zr(rw+lam[2]*(O-raw[2])**2*(p(u)[17]-p(u)[14])/2)
                if 0 not in rw:badX.append((key(t),rw))
                if t==((),)*7:zr(rw)
            n0+=1
    assert n0==200 and nn==1205 and nH==20
    b7=((),)*6;t=((b7,),)
    zr(p(t)[17]-p(t)[14]);zr(mr(t,1,True)-mr(t,2)/2)
    assert badX and badY and ofs
    print(name,"1205 through10, 200 true d2 paid, original safe double-unary H1 paid; 20 actual separated a/u profiles")
    for v,L in (("remaining raw-w d1",badX),("remaining d3",badY),("all size11",ofs)):
        a,b=min(L,key=lambda t:t[0])
        print(name,v,len(L),"first intrinsic tree",a,b.str(20))

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
