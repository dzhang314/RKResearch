from front13 import *
def run():
 F=get4();G=tailinputs(F);pc=G['p'];m0=F['M0'];bc=G['B6'];six=F['cc'];nu=[sum((((x/F['l']-F['tau'])*pp(m0,x)*x**j/nz(pc(x)*bc.derivative()(x)))for x in six),Z)for j in range(4)]
 m=G['meas'][1:4];w=G['W'][1:4];ell=lambda j,p:sum((W*(1-x)**(j+1)*pc(x)*pp(pri(mul(m0,p)),x)for x,W in zip(m,w)),Z)
 L0=[ell(0,[Z]*j+[O])for j in range(4)];L1=[ell(1,[Z]*j+[O])for j in range(3)]
 D0=M([nu[:2],L0[:2]]).det();D1=M([nu[:3],nu[1:],L1]).det()
 S=F['coef'][:2]+[O];xp=[Z]+S;check([dot(S,nu[:3]),dot(S,nu[1:]),ell(0,S)],'1e-95')
 a=ell(1,S);b=ell(0,xp);p=pc.coeffs();W=pri(mul([O,-2*O,O],p));int1=add([pp(W,O)],W,-1);forward=sum((v/(k+1)for k,v in enumerate(mul(F['pv'],int1))),Z);clocked=sum((v/(k+2)for k,v in enumerate(F['prod'])),Z);check([a-forward,b-clocked],'1e-95')
 for v in [a,b,D0,D1,nu[0]]:nz(v)
 print('order 13 original cut (internal-node expression)',ell(0,S).str(8))
 print('order 14 left-mark and right-mark cuts',a.str(14),b.str(14))
 print('front-only functional minor and three-by-three test',D0.str(13),D1.str(13))
 print('normalized by quartic leading coefficient',*[z.str(13)for z in [a/pc[4],b/pc[4]]])
if __name__=='__main__':run()
