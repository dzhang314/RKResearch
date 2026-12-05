"""Characteristic-zero fixed-label census of the original grade-six continuation equations."""
from pathlib import Path
from collections import Counter
import runpy
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,rat,X,solve=(d[k] for k in ('s','p','ratio','T','solve'))
P=X*X*(X-2)*rat(1,4);B=(X-2)*P;K=-X**2*(6*X**2-23*X+21)*rat(1,12)
J=X**3*(3*X**2-15*X+20)*rat(1,48);D0=-X*X*rat(1,4)-5*X*rat(1,4)+rat(7,2)
def constraints(x,y,w,vw):
 M=X*(X-1)*(X-2)*(X-x)*(X-y);ls=[1,2,x,y,w]
 V=[int(P(r)) for r in ls];V[1]=1;V[-1]=vw;H=[int(K(r)) for r in ls];H[-1]=(int(J(w))+int(D0(w))*vw)%p
 A=[[v*(r-2)*r**i for i in range(3)]+[h,r*h]for r,v,h in zip(ls,V,H)]
 delta=((w-2)*vw-int(B(w)))%p;assert delta
 rows=[]
 for op,S in enumerate([K,X*B-M*rat(1,4),X**5-M]):
  def ext(z,v,h):
   IS=S.integral() if z is X else int(S.integral()(z))
   return IS+2*int(S[1])*v+rat(4,3)*int(S[2])*v+int(S[3])*(2-z)*v+rat(4,5)*int(S[4])*(h-(rat(4,3)+z*z-2)*v)+[v,-rat(2,3)*v,8*v-rat(1,6)*z**6][op]
  ys=[ext(r,v,h)%p for r,v,h in zip(ls,V,H)]
  cx=solve(A,ys);beta=rat([H[-1],w*(w-2)*vw,w**5][op]-int(S(w)),delta)
  def val(v,h):return (X-2)*v*sum(cx[j]*X**j for j in range(3))+h*(cx[3]+X*cx[4])-ext(X,v,h)-rat(4,5)*beta*(h-J-D0*v)
  c=val(0,0);rows.append([val(1,0)-c,val(0,1)-c,-c])
 return rows
def main():
    ct=Counter()
    for t in s['roots']:
        tval=int(s['red'](t)[0]);a,b,c=[rat(5*int(s['red'](r)[0]),2*tval) for r in s['gauss'](t)]
        fixed=[rat(5*int(s['red'](r)[0]),2*tval) for r in s['fixed'][1:]]
        assert len(set([0,1,2,a,b,c,*fixed]))==12
        for h in fixed:
            rs=constraints(a,c,h,0)
            assert any(int(BB(h)) for _,BB,_ in rs);ct['repeat']+=1
            assert all((int(BB(h))*int(J(h))-int(CC(h)))%p==0 for _,BB,CC in rs)
            for u in fixed:
                if u!=h:
                    assert any(int(CC(u)) for _,_,CC in rs);ct['fixed']+=1
            vb=rat(25,256)
            eq=[(int(BB(b)),(int(CC(b))-vb*int(AA(b)))%p) for AA,BB,CC in rs]
            assert any((aa*dd-bb*cc)%p for aa,bb in eq for cc,dd in eq);ct['mid']+=1
    assert ct=={'repeat':30,'fixed':150,'mid':30}
    print('30 donor/fixed-label choices: a repeated exceptional fixed row is forced to retain its first fifth-grade value in each.')
    print('All 150 other truthful fixed clocks fail, and all 30 prescribed-cubic midpoint candidates fail even with arbitrary fifth-grade value.')
if __name__=='__main__':main()
