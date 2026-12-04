"""Print the physical full tableau with decimal interval enclosures as JSON."""
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    import replay as r
def fmt(a):return a.str(18)
arr=[[fmt(row[j] if j<len(row) else r.Z)for j in range(20)]for row in r.K]
print(json.dumps({"format":"Physical real tableau; quoted strings are outward Arb decimal balls, not exact decimal coefficients.","stages":20,"exact_order":13,"A":arr,"b":[fmt(z)for z in r.wts],"c":[fmt(z)for z in r.cx]},indent=2))
