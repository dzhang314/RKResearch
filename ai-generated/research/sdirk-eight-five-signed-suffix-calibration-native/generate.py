"""Generate pinned, collision-safe arithmetic for the literal five signed normalization sites."""
from pathlib import Path
from dataclasses import dataclass
from math import lcm
import sys,numbers,functools,itertools
sys.set_int_max_str_digits(0)
import calibration_bank as tb
from calibration_bank import Q,Z,D,T,Y,f,iv,SROOT
NS='RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared'
def header(im):
    return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+n+'\n' for n in im)+'\n@[expose] public section\nnamespace '+NS+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.RationalCircuit\nopen RKCert.Portable.SDIRK8DepthSevenRealDiagonals\n'
def save(out,name,txt):
    (out/(name+'.lean')).write_text(txt+'\nend '+NS+'\n')
def mag(x):return sum(abs(int(q)) for q in x)
def li(P):return '['+','.join(map(str,P))+']'
@dataclass
class E:
    code:str
    stmt:str
    raw:object
    d:int
    room:int
    def __mul__(a,b):
        if not isinstance(b,E):return a.co(b)
        return E('(.times '+a.code+' '+b.code+')','('+a.stmt+'*'+b.stmt+')',a.raw*b.raw,a.d*b.d,a.room*b.room)
    def co(a,k):
        return E('(.coeff ('+str(k)+') '+a.code+')','(('+str(k)+':Int):K)*('+a.stmt+')',k*a.raw,a.d,abs(k)*a.room)
    def __add__(a,b):
        if not isinstance(b,E):b=ONE.co(b)
        d=lcm(a.d,b.d);u=d//a.d;v=d//b.d
        return E('(.plus '+str(d)+' '+a.code+' '+b.code+')','('+a.stmt+'+'+b.stmt+')',u*a.raw+v*b.raw,d,u*a.room+v*b.room)
    def __sub__(a,b):return a+b.co(-1)
    def __neg__(a):return a.co(-1)
def name(a,z,d=None):
    num=z.numer() if d is None else z; d=int(z.denom()) if d is None else d
    return E('(.atom ('+a+'))','('+a+').value g',num,d,mag(num))
ONE=name('oneSmall',Q([1]));GAM=name('diagSmall',Q([0,1]))
def powe(a,k):
    if k==0:return ONE
    return functools.reduce(lambda x,y:x*y,[a]*k)
def sumE(v):return functools.reduce(lambda x,y:x+y,v)
def modcheck(e):
    q,r=divmod(e.raw,D);assert not r
    base=1<<(max(e.room,mag(q)*mag(D)+1).bit_length()+2)
    return base,len(q)
def gate(i,a,b,goal=None,tail=None):
    e=a-b;base,slots=modcheck(e)
    hp='t'+i
    x='\nprivate def '+hp+' : Term := '+e.code[1:-1]+'\n'
    x+=f'\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 4000000 in\nprivate theorem chk{i} : ok {hp}=true ∧ decodedCheck {base} {slots} (num {hp}) d42=true := by decide\n'
    goal=goal or a.stmt+'='+b.stmt
    x+=f'\ntheorem {i} {{K : Type*}} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :\n    '+goal+f' := by\n  have e:=zero_of_check {hp} g root chk{i}.1 chk{i}.2\n  change '+e.stmt+'=0 at e\n'
    x+='  simp at e\n' if any(k in e.stmt for k in ('oneSmall','diagSmall',':Int')) else ''
    x+=(tail or '  linear_combination e')+'\n'
    return x
def dat(z):
    return '⟨'+li(z.numer())+','+str(z.denom())+'⟩'
def vec(n,ps):
    return 'def '+n+' : Fin 5→Atom\n'+''.join('  | '+str(i if i<4 else '_')+'=>'+dat(z)+'\n' for i,z in enumerate(ps))+'\n'
def emit(out):
    ys,xs,nus,rs,*_=tb.run()
    h=header(['RationalRootCircuit','SDIRK8FortyTwoClockData','SDIRK8FiveSuffixNormalize'])
    h+='\ndef oneSmall : Atom := ⟨[1],1⟩\ndef diagSmall : Atom := ⟨[0,1],1⟩\n'
    h+='\n@[simp] theorem one_small {K : Type*} [Field K] (g : K) : oneSmall.value g=1 := by simp [oneSmall,Atom.value,eval]\n'
    h+='\n@[simp] theorem diag_small {K : Type*} [Field K] (g : K) : diagSmall.value g=g := by simp [diagSmall,Atom.value,eval]\n'
    h+='\ndef yAtom (i : Fin 5) : Atom := ⟨clockNum i,carrierScale.natAbs⟩\n'
    h+=vec('nuAtom',nus)+vec('rAtom',rs)+vec('invNu',list(map(iv,nus)))
    z=[(i,j) for i in range(5) for j in range(i+1,5)]
    for i,j in z:h+=f'def diffinv{i}{j} : Atom := '+dat(iv(ys[i]-ys[j]))+'\n'
    save(out,'SDIRK8SignedFiveCalibrationData',h)
    mats=[name(f'yAtom {i}',v,T) for i,v in enumerate(Y)]
    nu=[name(f'nuAtom {i}',v)for i,v in enumerate(nus)];r=[name(f'rAtom {i}',v)for i,v in enumerate(rs)]
    eqs=[]
    for i,j in z:
        Eij=mats[i]-mats[j];v=name(f'diffinv{i}{j}',iv(ys[i]-ys[j]))
        eqs.append(gate(f'gap{i}{j}',Eij*v,ONE,goal=f'(yAtom {i}).value g≠(yAtom {j}).value g',
            tail='  intro hz\n  rw [hz,sub_self] at e <;> simp_all only [sub_eq_add_neg,add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero]') .replace('rw [hz,sub_self] at e <;> simp_all only [sub_eq_add_neg,add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero]',
                'rw [hz] at e\n  simp only [add_neg_cancel,zero_mul,zero_add,neg_eq_zero,one_ne_zero] at e'))
    for i,v in enumerate(nus):
        a=nu[i]*name(f'invNu {i}',iv(v))
        eqs.append(gate(f'live{i}',a,ONE,goal=f'(nuAtom {i}).value g≠0',tail=f'  intro vanish\n  rw [vanish,zero_mul,zero_add,neg_eq_zero] at e\n  exact one_ne_zero e'))
    for k in range(5):
        a=sumE([nu[i]*powe(mats[i],k) for i in range(5)])
        mom=[(1680,-20160,60480,-40320),(336,-5040,20160,-20160),(112,-2016,10080,-13440),(48,-1008,6048,-10080),(24,-576,4032,-8064)][k]
        b=sumE([powe(GAM,j).co(co) for j,co in enumerate(mom)])
        eqs.append(gate(f'mass{k}',a,b,goal=f'FiveSiteCardinal.moment (fun i=>(nuAtom i).value g) (fun i=>(yAtom i).value g) {k}=FivePrefix.M g {k}',
          tail=f'  norm_num [FiveSiteCardinal.moment,Fin.sum_univ_succ,FivePrefix.M,FivePrefix.momentCoeffs,eval]\n  linear_combination e'))
    for k in range(3):
        a=sumE([nu[i]*r[i]*powe(mats[i],k) for i in range(5)])
        eqs.append(gate(f'orth{k}',a,ONE.co(0),goal=f'FiveSiteCardinal.moment (fun i=>(nuAtom i).value g*(rAtom i).value g) (fun i=>(yAtom i).value g) {k}=0',
          tail=f'  norm_num [FiveSiteCardinal.moment,Fin.sum_univ_succ]\n  linear_combination e'))
    eqs.append(gate('firstHead',r[0],powe(GAM,2),goal='(rAtom 0).value g=g^2'))
    eqs.append(gate('secondHead',r[1],(GAM*mats[1]+(mats[1]-GAM)*GAM).co(2)-powe(mats[1],2),goal='(rAtom 1).value g=CubicReads.firstQuadratic g ((yAtom 1).value g)',tail='  unfold CubicReads.firstQuadratic\n  linear_combination e'))
    plan=[]
    for v in range(0,len(eqs),2):
        n='SDIRK8SignedFiveCalibration'+str(v//2).zfill(2);plan.append(n)
        save(out,n,header(['SDIRK8SignedFiveCalibrationData'])+''.join(eqs[v:v+2]))
    print('calibration proof count',len(eqs),'modules',len(plan))
    return plan
if __name__=='__main__':emit(Path(sys.argv[1]))
