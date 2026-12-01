from fixed import *
def run():
 f,h,r,s,b,dl=original();at47=F(list(map(int,f)),47);fs=at47.factor()[1];assert at47.degree()==12 and len(fs)==1 and fs[0][0].degree()==12 and fs[0][1]==1
 signs=absSturm(f);print('original primitive degree-twelve norm irreducible also at 47; exact rational Sturm variations',signs,'all 12 real',flush=True);print('two exact forbidden linear divisions per ratio in Q[gamma]/D12; residual quartic Segre bidegree (13,13); common coefficient denominator',dl,flush=True);rows=[]
 for p,g in[(1087,878),(1093,29)]:
  z=F(list(map(int,f)),p);assert z.degree()==12 and not z(g)and z.derivative()(g)and dl%p;rv=sum(frac(c,p)*pow(g,i,p)for i,c in enumerate(r))%p;w,ss,ds=field(s,b,p,g);print('complete place',p,'gamma',g,'forbidden ratio',rv,'two full original degrees 468; all residual factor degrees',ds,'true fourth CRT gcd one',flush=True)
  rows.append(dict(p=p,g=g,forbidden=rv,F=list(map(int,w)),u=list(map(int,ss)),ds=ds))
 return dict(D12=list(map(int,f)),r=[str(a)for a in r],den=dl,sturm=signs,rows=rows)
if __name__=='__main__':
 r=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(r)
 else:assert f.read_text()==r
