#!/usr/bin/env python3
"""One selected W-right coordinate, via the already published c2.b helpers.

The locked helper is loaded under a non-main module name; its old replay and
output are never called. This version enables only c2.c. The c3 rows remain
fail-closed until their separate stock left/sign sources are pinned.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

PKT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
HELPER = PKT + "exact-w0-c2b.py"
H_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
H_RECEIPT = PKT + "receipt.json"
H_REC_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
CLOCK_BANK_SHA = "fb5cf0a0c4815218939dbcb8fa75e785064f436edd2a75daedcb411d0f3ee2a4"
W_PACKET_SHA = "5e4fd6e93f2ae174d499203790f4e09e2ba87dec7e21cf72fe122d9ae61ae766"
COORDINATE_PINS = {
    "c2c": {
        "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ClockPolarBank": CLOCK_BANK_SHA,
        "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0WPacketRead": W_PACKET_SHA,
    },
    "c3a": None,
    "c3b": None,
    "c3c": None,
}
# left kernel, moment, stored-weight sign for the negative outer program,
# short weight width, data suffix. Only c2c is executable below.
SLOTS = {
    "c2c": ("J", "clock", 1, 6, "C2Clock"),
    "c3a": ("W", "strict", -1, 7, "C3Strict"),
    "c3b": ("W", "mass", -1, 6, "C3Mass"),
    "c3c": ("W", "clock", -1, 6, "C3Clock"),
}
LEFT_W = ((-136,-96), (64,44), (-16,-8), (-20,-8), (24,-8), (-48,32))


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned_bytes(p, h):
    need(p.is_file() and not p.is_symlink() and p.stat().st_size <= 64*1024,
         f"bad immutable input {p}")
    data = p.read_bytes()
    need(len(data) <= 64*1024 and sha(data) == h, f"immutable hash mismatch {p}")
    return data


def locked_helpers(repo):
    hpath = repo / HELPER
    raw = pinned_bytes(hpath, H_SHA)
    rec = json.loads(pinned_bytes(repo / H_RECEIPT, H_REC_SHA))
    need(rec["generator_sha256"] == H_SHA and rec["selector"] == "W0 doubled signed c2.b only",
         "published helper provenance mismatch")
    B = {"__name__": "_rk_w0_c2b_locked_helpers", "__file__": str(hpath)}
    exec(compile(raw, str(hpath), "exec"), B)
    need(len(B["PINS"]) == 21 and B["N"] == 33 and B["RAW"] == 42 and B["WL"] == 6 and
         not any(B["observed"].values()), "unexpected locked helper schema or invocation")
    return B


def moment_matrices(B, mass, channel):
    mul = B["mul"]
    H = [[(mass[i+j+2], -mass[i+j+1]) for j in range(4)] for i in range(4)]
    if channel == "strict":
        return H, None
    if channel == "mass":
        return H, [[mass[i+j+1] for j in range(4)] for i in range(4)]
    need(channel == "clock", "bad moment channel")
    # Row factor: the left time-word index is i, not j.
    return H, [[mul(i+1, mass[i+j+2]) for j in range(4)] for i in range(4)]


def short_weights(B, left_kind, channel, width):
    mul, guard, total, conv = (B[x] for x in ("mul","guard","total","conv"))
    H, M = moment_matrices(B, B["stock_moments"](), channel)
    left = B["LEFT_J"] if left_kind == "J" else LEFT_W
    bank = []
    for k, l in B["PAIRS"]:
        row = [[0]*width for _ in range(2)]
        for f, (i, j) in enumerate(B["PAIRS"]):
            if M is None:
                a, b = conv(H[i][k],H[j][l],3), conv(H[i][l],H[j][k],3)
                coeff = [guard(x-y) for x, y in zip(a,b)]
            else:
                coeff = [
                    total((mul(M[i][k],H[j][l][e]),mul(H[i][k][e],M[j][l]),
                           -mul(M[i][l],H[j][k][e]),-mul(H[i][l][e],M[j][k])))
                    for e in range(2)]
            for e, d in enumerate(coeff):
                s = B["SHIFT"][f]+e
                for h, a in enumerate(left[f]):
                    row[h][s] = guard(row[h][s]+mul(a,d))
        bank.append(row)
    return bank, M


def direct_vectors(B, left_kind):
    mul, guard, total = (B[x] for x in ("mul","guard","total"))
    u = (1,1)
    def sc(k,x):
        return tuple(mul(k,a) for a in x)
    def sub(x,y):
        return tuple(guard(a-b) for a,b in zip(x,y))
    def prod(x,y):
        a,b = x
        c,d = y
        return (total((mul(a,c),mul(2,mul(b,d)))),total((mul(a,d),mul(b,c))))
    u1, u2 = sub(u,(1,0)), sub(u,(2,0))
    if left_kind == "J":
        return ((3,(-1,0)),(2,(3,0)),(1,(-3,0)),(0,(1,0))), \
               ((2,u1),(1,sub((3,0),sc(2,u))),(0,sub(u,(2,0))),(0,(0,0))), 4
    need(left_kind == "W", "bad left kernel")
    # Original rearHead and rearHop, in the integral a^2=2 basis.
    a = sc(2,prod(prod(u,u),u1))
    b = sc(-2,prod(prod(u,sub(sc(2,u),(1,0))),u2))
    c = sc(2,prod(prod(u1,u1),u2))
    return ((3,sc(-1,a)),(2,sub(a,b)),(1,sub(b,c)),(0,c)), \
           ((2,a),(1,b),(0,c),(0,(0,0))), 1


def direct_weights(B, left_kind, channel, width, expected_mark):
    mul, guard, total, conv = (B[x] for x in ("mul","guard","total","conv"))
    mass = [0]*9
    mass[8] = 1
    for j in range(7,0,-1):
        mass[j] = mul(j+1,mass[j+1])
    H = [[(mass[i+j+2], -mass[i+j+1]) for j in range(4)] for i in range(4)]
    if channel == "strict":
        M = None
    elif channel == "mass":
        M = [[mass[i+j+1] for j in range(4)] for i in range(4)]
    else:
        need(channel == "clock", "bad independent moment channel")
        # Independent marked read: subtract the right index (j+1)
        # from the stock mass recurrence. A transposed row factor
        # cannot pass the whole-matrix comparison below.
        M = [[guard(mass[i+j+1]-mul(j+1,mass[i+j+2])) for j in range(4)] for i in range(4)]
        need(M[0][1] != M[1][0], "clock witness lost row/column asymmetry")
    need(M == expected_mark, "direct marked-moment orientation mismatch")
    w,r,s = direct_vectors(B,left_kind)

    def push(mat, x, top):
        out = [[[0]*(top+len(mat[0][0])) for _ in range(2)] for _ in range(4)]
        for k in range(4):
            for i, (f,y) in enumerate(x):
                for e,v in enumerate(mat[i][k]):
                    for j,a in enumerate(y):
                        if a:
                            out[k][j][f+e] = guard(out[k][j][f+e]+mul(v,a))
        return out

    h_w,h_r = push(H,w,3),push(H,r,2)
    if M is not None:
        mat = [[(q,) for q in row] for row in M]
        m_w,m_r = push(mat,w,3),push(mat,r,2)
    else:
        m_w,m_r = h_w,h_r

    def prod_pair(x,y):
        a,b = x
        c,d = y
        size = width+1
        ac,ad = conv(a,c,size),conv(a,d,size)
        if not any(b):
            return ac,ad
        bc,bd = conv(b,c,size),conv(b,d,size)
        return ([total((r,s,s)) for r,s in zip(ac,bd)],[guard(r+s) for r,s in zip(ad,bc)])

    def exterior(P,Q,k,l):
        a,b = prod_pair(P[k],Q[l]),prod_pair(P[l],Q[k])
        return [[guard(x-y) for x,y in zip(p,q)] for p,q in zip(a,b)]

    out = []
    for k,l in B["PAIRS"]:
        e = exterior(h_w,h_r,k,l) if M is None else exterior(m_w,h_r,k,l)
        if M is not None:
            v = exterior(h_w,m_r,k,l)
            e = [[guard(x+y) for x,y in zip(p,q)] for p,q in zip(e,v)]
        row = [[mul(s,d) for d in q] for q in e]
        need(all(q[width] == 0 for q in row), "direct pushed wedge top slot did not cancel")
        out.append([q[:width] for q in row])
    return out



def emit(B, coordinate, label, weights, rem, carry):
    fvec, flist = B["fmt_vec"], B["fmt_list"]
    ws = fvec(fvec(flist(w) for w in row) for row in weights)
    rs, cs = fvec(flist(row) for row in rem), fvec(flist(row) for row in carry)
    return f"""module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry

@[expose] public section

/-! Data only: selected W-right coordinate {coordinate},
short projected weights and signed carry. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0{label}Weights : Fin 6→Fin 2→ZP :=
  {ws}

def quadraticW0{label}Remainder : QuadraticTimeTapes :=
  {rs}

def quadraticW0{label}Carry : QuadraticTimeTapes :=
  {cs}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector", required=True, choices=tuple(SLOTS))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    extra = COORDINATE_PINS[args.selector]
    need(args.selector == "c2c" and extra is not None,
         f"{args.selector} is held: no enabled left-kernel/sign pin")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "output must be absolute, isolated and absent")
    left, channel, sign, width, label = SLOTS[args.selector]
    B = locked_helpers(args.repo)
    need(B["CAPS"] == {"input_file_bytes":65536,"output_total_bytes":65536,
                       "scalar_products":17000,"packed_products":2400,"exact_divisions":80,
                       "scalar_bits":800,"packed_bits":35008},
         "locked helper cap schema mismatch")
    B["WL"] = width
    B["RAW"] = B["N"]+width-1+4
    need((B["RAW"], B["RADIX_BITS"], B["DEN"]) == (42,832,449821627807829572516),
         "unexpected active coordinate cap or denominator")
    pins = dict(B["PINS"])
    need(not set(pins).intersection(extra), "coordinate pin collision")
    pins.update(extra)
    need(len(pins) == 23, "wrong active coordinate pin count")
    files = {n:B["pin"](args.repo/(B["PREFIX"]+n+".lean"),h) for n,h in pins.items()}
    paid = [B["original_tape"](files[B["JET"]],files[B["INPUT"]])]
    for n, digits, _ in B["POWER_SPEC"]:
        paid.append(B["paid_tape"](files[B["NS"]+"W0"+n], n, digits))
    need([len(p[0]) for p in paid] == [19,33,33,33,33,33], "paid tape dimensions")
    p, marked = short_weights(B,left,channel,width)
    q = direct_weights(B,left,channel,width,marked)
    need(p == q, "independent direct pushed moment stencil mismatch")
    need(all(abs(a).bit_length() <= 46 for row in p for w in row for a in w),
         "short projected weight bit cap")
    # The published W program has negative outer sign. A future
    # positive c3 endpoint will store negated left weights instead.
    need(sign in (1,-1), "bad stored weight orientation")
    def orient(bank):
        return bank if sign == 1 else [[[-a for a in w] for w in row] for row in bank]
    weight, reference = orient(p), orient(q)
    w, dw = B["unshifted_W_rows"](B["PAIR_ROWS"]), B["independent_W_rows"]()
    need(w == dw, "independent integer cubic expansion mismatch")
    dp = B["denom_powers"]()
    rem, carry = B["primary_coordinate"](paid, dp, w, weight)
    need(len(rem) == len(carry) == 4 and all(len(x) == B["N"] for x in rem) and
         all(len(x) == B["RAW"]-B["N"] for x in carry), "candidate width")
    bounds = B["check_packed"](paid, dp, w, dw, reference, rem, carry)
    need(B["observed"]["exact_divisions"] == 80, "unexpected exact-division count")
    data = emit(B,args.selector,label,weight,rem,carry)
    leaf = B["NS"]+"W0"+label+"Data.lean"
    order = f"{sha(data)}  {B['PREFIX']}{leaf}\n".encode("ascii")
    receipt_obj = {
        "selector": args.selector, "scope": "one coordinate of candidate data; no Lean or determinant",
        "left_kernel": left, "moment_mode": channel, "stored_weight_sign": sign,
        "input_pins": {B["PREFIX"]+n+".lean":h for n,h in pins.items()},
        "generator_sha256": sha(Path(__file__).read_bytes()), "helper_sha256": H_SHA,
        "helper_receipt_sha256": H_REC_SHA, "denominator": B["DEN"], "left_scale": 2,
        "input_denominator_powers": [1,2,3,4,5,6], "right_W_denominator_power": 6,
        "slot_widths": [19,33,33,33,33,33,width,B["RAW"],B["N"],B["RAW"]-B["N"]],
        "moment_stencil_checked_slots": [6,2,width], "checked_marked_matrix_entries": 16,
        "clock_row_and_column_formula_agree": True, "radix_exponent": B["RADIX_BITS"],
        "strict_bound_bits": bounds, "caps": B["CAPS"], "observed": B["observed"],
        "lean_sha256": sha(data), "order_sha256": sha(order),
        "stencil_sha256": sha(json.dumps(weight,separators=(",",":")).encode("ascii")),
    }
    receipt = (json.dumps(receipt_obj,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= B["CAPS"]["output_total_bytes"], "output byte cap")
    out.mkdir(exist_ok=False)
    for n,v in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/n).open("xb") as f:
            f.write(v)
    print(json.dumps({"selector":args.selector,"observed":B["observed"],
                      "lean_sha256":sha(data),"order_sha256":sha(order),
                      "receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
