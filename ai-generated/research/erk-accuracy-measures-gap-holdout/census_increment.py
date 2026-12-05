"""Append tested manifests to frozen prior census, using the SAME polynomial/rational equiv."""
import argparse,sys,gzip,json
from pathlib import Path
from collections import Counter,defaultdict
B=Path(__file__).resolve().parent;p=argparse.ArgumentParser();p.add_argument('--previous',required=True,type=Path);p.add_argument('--spatial',required=True,type=Path);args=p.parse_args();sys.path.insert(0,str(args.previous));import census as c
rows=c.readj(args.previous/'census-results.json.gz')['rows'];new={}
def fields(s):
    if 'log(' in str([s['equations'],s['aux']]):raise c.Unresolved('logarithm of a state')
    return c.atlas(s)
for src,ss in [('structural gap holdout',c.readj(B/'catalog.json')),('spatial/atmospheric holdout',c.readj(args.spatial))]:
    for sp in ss:
        n=sp['id'];z=dict(study=src,id=n,group=sp.get('duplicate_group') or n,domain=sp.get('broad_domain',sp['domain']),subtype=sp['subtype'],dimension=len(sp['variables']),reference=sp['source'])
        try:k,h,d,r=c.fp(*fields(sp));z.update(kind=k,signature=h,degree=d,rule=r)
        except (c.Unresolved,TypeError,StopIteration,c.PolynomialError,ValueError,ZeroDivisionError,KeyError) as ex:z.update(kind='unclassified',why=str(ex))
        rows.append(z);new[n]=z
def count(R):
    by=defaultdict(list)
    for r in R:by[r['group']].append(r)
    chosen=[min(rs,key=lambda r:(r['kind']=='unclassified',R.index(r))) for rs in by.values()]
    kind={k:len({r['signature'] for r in chosen if r['kind']==k}) for k in ('polynomial','rational')}
    return {'entries':len(R),'family_candidates':len(by),'fingerprinted_representatives':sum('signature' in r for r in chosen),'distinct':kind,'unclassified_representatives':sum(r['kind']=='unclassified' for r in chosen)}
meta={'prior':count(rows[:-len(new)]),'current':count(rows),'additional':new}
print(json.dumps({k:v for k,v in meta.items() if k!='additional'},indent=1));(B/'census-increment.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
