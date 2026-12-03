"""Generate packed univariate identities and their precise affine-coordinate interpretations."""
from flint import fmpz_poly as Z
from circuits import O,program,offLead,ms,mp,mx,mt,determinant
G=Z([0,1]);P='SDIRK8CentralSecant'
fg='variable {K : Type*} [Field K]\n'
def lit(x):return '['+','.join(str(int(e)) for e in x)+']'
def kk(s):return {'sec':'sec','diag':'on','two':'quad'}[s]
def lname(q,n):return kk(q)+('Three' if n==3 else 'Two')
def lhead(q):return ' '.join(f'(lh g {j})' for j in range(3 if q=='two' else 4))
def fnParam(q,n):return lhead(q)+f' (values g f{n})'
def guardT(q,n,c):
    return int(c)*(O('g')**2*(O('c') if n==3 else O(1)))
def var(k):
    if k=='g':return 'g'
    if k in ('h','a','b','c'):return '(lh g '+str(['h','a','b','c'].index(k))+')'
    raise ValueError(k)
def nn(v):
    if v.k=='v':return {'g':'ng','c':'nc'}[v.a]
    if v.k=='k':return '(mul_ne_zero (by norm_num) '+nn(v.b)+')'
    assert v.k=='*'
    return '(mul_ne_zero '+nn(v.a)+' '+nn(v.b)+')'
def build(D,unit):
    env={'g':('gx',G)}
    env.update({k:(f'L {i}',D['L'][i]) for i,k in enumerate(['h','a','b','c'])})
    def packed(k,L,R,e,priv='private '):
        q,m=L.data(lambda a:e[a][1]);t,n=R.data(lambda a:e[a][1]);assert q==t,k
        lookup=lambda a:e[a][0]
        size=(m+n).bit_length();base=(f"(2^{size})" if size<=256 else str(1<<size))
        return f'\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 2200000 in\n{priv}theorem {k} : equalCheck {base}\n    '+L.expr(lookup)+'\n    '+R.expr(lookup)+'=true := by decide\n'
    plens={}
    for q,n in [('sec',3),('sec',2),('diag',3),('diag',2),('two',2)]:
        nm=lname(q,n);rr=D['twoRow'] if q=='two' else D[q+'R'+str(n)]
        name=P+nm.title()+'Data'
        data=''.join(f'def {nm}{j} : ZP := {lit(u)}\n' for j,u in enumerate(rr))
        data+=f'\n{fg}\ndef {nm} (g : K) : Triple K := ⟨'+','.join(f'eval {nm}{j} g' for j in range(len(rr)))+(',0' if len(rr)==2 else '')+'⟩'
        unit(name,[P+'Model'+str(n),P+kk(q).title()+'Reduction'],data)
        row,_=program(q);e=env.copy();e.update({'f'+str(k):(f'f{n} {k}',u) for k,u in enumerate(D['F'+str(n)])})
        e.update({nm+str(j):(nm+str(j),u) for j,u in enumerate(rr)})
        page=fg;names=[]
        for j,u in enumerate(rr):
            pos='abc'[j];k=nm+'Packed'+str(j)
            raw=row[j];Y=O(nm+str(j))
            gur=O(1) if q=='two' else guardT(q,n,D[q+'Scale'+str(n)])
            target=gur*Y;page+=packed(k,raw,target,e)
            l=f'({kk(q)}Row {fnParam(q,n)}).{pos}'
            bare=f'({nm} g).{pos}'
            right=bare if q=='two' else gur.target(var)+'*'+bare
            rv=right if q=='two' else gur.target(lambda j:'(eval gx g)' if j=='g' else var(j))+'*'+bare
            ck=nm+'Paid'+str(j);names.append(ck)
            page+=f'''
theorem {ck} (g : K) : {l}={right} := by
  have e:=eq_of_packed g {k}
  change {l}={rv} at e
  '''+('exact e' if q=='two' else 'simpa only [gx_value] using e')+'\n'
        if q!='two':
            x='s p' if q=='sec' else 'x (x*x)'; xp=x if q=='sec' else '(2*x) (x*x)'
            z='s p' if q=='sec' else 'x';dz='Secant' if q=='sec' else 'value3'
            cond=f'{dz} {lhead(q)} {z}'+('' if q=='sec' else '=0')
            page+=f'''
theorem {nm}_zero [CharZero K] (g {z} : K) (ng : g≠0){(" (nc : lh g 3≠0)" if n==3 else "")}
    (e : {cond}) (H : phi{n} g {xp}=0) : aff ({nm} g) {x}=0 := by
  have raw:={kk(q)}_reduction {lhead(q)} {z} (values g f{n}) e
  rw [model{n},H,mul_zero] at raw
  exact divide_row raw {nn(gur)} '''+' '.join('('+k+' g)' for k in names)+'\n'
        else:
            page+=f'''
theorem quadTwo_zero (g x : K) (e : lh g 0+lh g 1*x+lh g 2*x^2=0) (H : phi2 g (2*x) (x*x)=0) :
    (quadTwo g).a+(quadTwo g).b*x=0 := by
  have z:=quad_reduction {lhead(q)} x (values g f2) e
  rw [model2,H,mul_zero] at z
  simpa only [aff,quadTwoPaid0,quadTwoPaid1,mul_zero,add_zero] using z
'''
        unit(P+nm.title()+'Coords',[name],page,['NormNum'])
    def family(q,n):
        nm=lname(q,n);rr=D['twoRow'] if q=='two' else D[q+'R'+str(n)]
        return [O(nm+str(j)) for j in range(len(rr))],{nm+str(j):(nm+str(j),u) for j,u in enumerate(rr)}
    for q in ['sec','diag','offLead','diagLead']:
        part={'sec':'Distinct','diag':'Repeated','offLead':'AbsDrop','diagLead':'SqDrop'}[q]
        ua,ub,m=D[q+'U'],D[q+'V'],D[q+'M']
        us=part.lower()+'U';vs=part.lower()+'V'
        body=f'def {us} : ZP := {lit(ua)}\ndef {vs} : ZP := {lit(ub)}\n'+fg
        e=env.copy();e.update({'U':(us,ua),'V':(vs,ub)})
        if q in ['sec','diag']:
            r,z=family(q,3);t,w=family(q,2);e.update(z);e.update(w)
            l=determinant(r,t,ms(r) if q=='sec' else mx(r))
            k=determinant(r,t,mp(r) if q=='sec' else mx(t))
            tar=m*((O('g')**2)*(O('c')**(2 if q=='sec' else 7)))
            hq=lhead(q);rh='('+lname(q,3)+' g)';th='('+lname(q,2)+' g)'
            dl='minor '+rh+' '+th+' ('+('pushS' if q=='sec' else 'pushX')+' '+hq+' '+rh+')'
            dr='minor '+rh+' '+th+' ('+('pushP' if q=='sec' else 'pushX')+' '+hq+' '+(rh if q=='sec' else th)+')'
            imp=[P+lname(q,n).title()+'Coords' for n in [3,2]]
        else:
            l=O('c');tar=O(m);dl='lh g 3'
            if q=='offLead':
                k=offLead();e.update({'f'+str(j):('f2 '+str(j),v) for j,v in enumerate(D['F2'])})
                dr='dropForm '+lhead('two')+' (values g f2)'
                imp=[P+'LeadingReduction',P+'Model2']
            else:
                r,zz=family('two',2);e.update(zz);v=mt(r);k=r[0]*v[1]-r[1]*v[0]
                dr='(quadTwo g).a*(lh g 2*(quadTwo g).a-lh g 1*(quadTwo g).b)-(quadTwo g).b*(0-lh g 0*(quadTwo g).b)'
                imp=[P+'LeadingReduction',P+'QuadtwoCoords']
        claim=part.lower()+'Identity'
        body+=packed(claim,O('U')*l+O('V')*k,tar,e)
        sL=f'eval {us} g*({dl})+eval {vs} g*({dr})'
        rhs=tar.target(lambda j:'(eval gx g)' if j=='g' else var(j)) if q in ['sec','diag'] else f'eval [{m}] g'
        body+=f'''
theorem {part.lower()}_impossible [CharZero K] (g : K) '''+('(ng : g≠0) (nc : lh g 3≠0) ' if q in ['sec','diag'] else '')+f'''
    (l : {dl}=0) (r : {dr}=0) : False := by
  have e:=eq_of_packed g {claim}
  change {sL}={rhs} at e
  rw [l,r,mul_zero,mul_zero,add_zero,'''+('gx_value' if q in ['sec','diag'] else 'integer_value')+'''] at e
  exact '''+(nn(tar)+' e.symm' if q in ['sec','diag'] else '(by norm_num : (('+str(m)+':ℤ):K)≠0) e.symm')+'\n'
        unit(P+part+'Exit',imp,body,['NormNum'])
