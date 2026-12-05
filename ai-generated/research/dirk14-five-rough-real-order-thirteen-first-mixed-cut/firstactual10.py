from dynamiccutjets import *
import dynamiccutjets as core
seeds={
'A':['.0577229134341','.168129366409','.419497288062','.6245684998305','.384060181906','1.669420475322','-.195163939769','.945405891892','.835140153749'],
'B':['.062848418655','.173794689066','.395089933111','.584442054537','.343281766530','.397962956045','1.88002831420','-.048898435485','.939835858513','.877234155124']}
bracks={'A':([('.128','.135'),('.415','.428'),('.616','.63')],[('.78','.83'),('.925','.955'),('.22','.315')]),'B':([('.068','.075'),('.392','.399'),('.628','.633')],[('.78','.83'),('.925','.955'),('.205','.219')])}
def newgate(case,*vals,ret=False):
    ty=type(vals[0]);o=ty(1)
    if case=='A':vec=[*vals[:4],o*1149/2000,o*4779/12500,*vals[4:]]
    else:vec=[*vals[:3],o*63087/100000,*vals[3:]]
    h=core.eval11(*vec,ret=True);u=h['u'];dp=h['d'];po=h['pole'];pb=h['pb'];kt=h['rho'];iv=inter(u,[-v*(1-dp*v-po)/pp(kt,v)for v in u]);hc=add(iv,pb,-pp(iv,o)/pp(pb,o));t=o*9/20;shape=pp(hc,t)/hc[4];a11,b11=h['cuts'][:2];ga=b11-h['al']*a11;gb=h['cuts'][2]
    out=h['cons']+[ga]+([]if case=='A'else[gb])+[shape];return (h,vec,hc,out)if ret else out
def cert10(case='A'):
    fb,mb=bracks[case]
    orig=core.calc8.__globals__['rootsin'];old=core.rootsin;oldp=core.chosen
    core.chosen=(1,2,0)if case=='A'else(0,1,2)
    core.rootsin=lambda p,b:orig(p,fb)
    core.calc8.__globals__['rootsin']=lambda p,b:orig(p,mb)
    try:
        seed=seeds[case];nn=len(seed);bx,de,rr,off=contraction(lambda *q:newgate(case,*q),seed,nn,radius='1e-145');nz(de);h,v,hc,out=newgate(case,*bx,ret=True);check(out,'1e-93')
        print('case, dimension, raw Jacobian, strict contraction',case,nn,de.str(12),rr.str(8));print('ordered shape',*[v.str(12)for v in bx]);print('sorted compensators',*[t.str(12)for t in h['fresh']]);print('prefix-ten scalar pair', (h['cuts'][1]-h['al']*h['cuts'][0]).str(9),h['cuts'][2].str(12))
        if case=='A':nz(h['cuts'][2])
        return h,v,hc
    finally:core.calc8.__globals__['rootsin']=orig;core.rootsin=old;core.chosen=oldp
if __name__=='__main__':cert10('A');cert10('B')
