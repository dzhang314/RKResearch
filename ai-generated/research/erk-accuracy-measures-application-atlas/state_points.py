from local import *
if __name__=='__main__':
    ans={}
    with G.context(precision=212):
        for s in S:
            t=G.mpfr(0);y=tuple(map(num,s['x0']));H=num(s['h']);yy,diff,k=ref(compile_model(s),t,y,2*H)
            ans[s['id']]={'t':['0',str(2*H)],'x':[[str(a) for a in y],[str(a) for a in yy]],'ref_disagreement':diff,'substeps':k}
    (BASE/'states.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
