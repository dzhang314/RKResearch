"""Replay sharp-gain intervals using rational dual SDP certificates.

No numerical SDP solver is used in verification.
"""
from verify import (Q, parse, forms, endpoint, phase_gain, phase_witnesses,
                    product, Path, json, hashlib, math, sys)
def certify_pd(V, out, L, lam):
    m = len(V)
    assert len(lam) == m and all(t >= 0 for t in lam)
    M = [[(L if j < m else lam[j-m])*(j == k) - out[j]*out[k]
          - sum(lam[i]*V[i][j]*V[i][k] for i in range(m))
          for k in range(2*m)] for j in range(2*m)]
    for j in range(2*m):
        p = M[j][j]
        assert p > 0, (j, "nonpositive pivot")
        for k in range(j+1, 2*m):
            for h in range(k, 2*m):
                M[k][h] -= M[k][j]*M[j][h]/p
                M[h][k] = M[k][h]

def root_interval(lo, hi):
    k = 10**8
    a = math.isqrt((lo.numerator*k*k)//lo.denominator)
    b = math.isqrt((hi.numerator*k*k)//hi.denominator)+1
    return [f"{a//k}.{a%k:08d}", f"{b//k}.{b%k:08d}"]

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    source = Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == "9bcf4ed484441fb7b70f07719c7826706dfc45ab340d6f531717bfcdb9b0f836"
    certificates = json.loads((here / "dual_certificates.json").read_text())
    phases = dict(phase_witnesses)
    phases["KVAERNO_7_4_5", "deduced"] = [
        "0", "2263/5636", "-42266/9827", "-17728/6385", "90/5363", "90/5363"
    ]

    verified = set()
    for name, A, b, c, start in parse(source.decode()):
        for mode in ("reevaluated", "deduced"):
            key = name+":"+mode
            if key not in certificates:
                continue
            cert = certificates[key]
            V, out = forms(A, b, start, mode, b == A[-1])
            L, lam = Q(cert["L"]), list(map(Q, cert["lambda"]))
            certify_pd(V, out, L, lam)
            p = phases[name, mode]
            # Repeated clocks use exactly the same phase.
            assert all(c[start+i] != c[start+j] or p[i] == p[j]
                       for i in range(len(p)) for j in range(i))
            g = phase_gain(V, out, p)
            scalar = max(endpoint(V, out, s)[0]
                         for s in product((-1,1), repeat=len(V)))
            assert scalar < g <= L
            lo, hi = root_interval(g, L)
            print(json.dumps({"name": name, "mode": mode, "gain": [lo, hi],
                              "scalar_upper": root_interval(scalar, scalar)[1],
                              "distinct_clocks": len(set(c[start:])) == len(V)}))
            if name != "KVAERNO_7_4_5":
                assert Q(hi)-Q(lo) <= Q(2, 10**8)
            verified.add(key)
    assert verified == set(certificates) and len(verified) == 7
