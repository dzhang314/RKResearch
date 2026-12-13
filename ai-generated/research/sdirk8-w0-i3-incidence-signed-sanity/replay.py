#!/usr/bin/env python3
"""One W=0 signed short-incidence sanity check, width 16, exact integers.

Check the pinned graded TapeRow/Wedge circuit by quartic convolution and
a separate biquadratic raw-mark pass. Output a receipt only, never a tape
or a purported Lean theorem. No other sample, original high-order
resultant, unpaid input, packing, imported generator, or automatic run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

ROOT = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
OLD = "SDIRK8CleanOpeningArchive"
PIN_ANCHOR = "0f937323ce530ba2a8c5e4ed9eecf9fe462a5d56"
PINS = {
    "GradedIntegralWord": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "SDIRK8CleanOpeningArchiveBrackets": "64fd8ecd4e1eb097485631d81c23cb993d2c33ec66f8a1e427c7091f00f803b5",
    "SDIRK8CleanOpeningArchiveDividedRows": "b12d63698dc9c47404d3bf4af41cd5cd923880e08fae42a123e753f4ae7a9b10",
    "SDIRK8CleanOpeningArchiveForward": "bf8a4f7ac10a7294a2e6f3ebb7b5d22ce7d4b2ac4cf3dacc33ca283f87064743",
    "SDIRK8CleanOpeningArchiveIncidence": "38d970d6091776571ed32dd7589692c059dfceeb1ff54cabbe3f4ea2651eb6ce",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortFactor": "fd557f9b567657d11888a49d5e55bbc40a4805f7888767b8a9518c0982a48a5e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortGradedRowMaps": "d199943a5d541899a51745b3ce730a411b713f4341a447c93ce344ca94b0258f",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortIntegralLedger": "2d2dca778eb046f30a1b9f643b158970761b2d6565a27b964dd4e198eddfa7db",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortOrdinarySuffixRows": "89d80c11b8c5d7c395e220b6613ab63d5adf0e5deb7fd3d9b51f6e1a62833fec",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeCoeffs": "e47395a20a2793060444e0749db64a63541d716bbec371d31d735aeb78843c4e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearGradeRows": "5132027550634520bd63d5c0bde21781b9cc853d185dd07054fb5117f684f6d7",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSignedScale": "3e382ebe934da645e89b36c736ae6a72cca79e689a0f14a8603219d9051506e2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSuffixBudgets": "0cf7194b5154d1caf5b653dd2e747185593e36ecd6b082a541cb7edb7bdb5aae",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior": "11b0ef7c0cef0d4980279eda13f39eea4512a1e8d9a27c72c857c922907b9b35",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOpeningQuotient": "a2e0c5fe3bfdf4b04a0f78be10d624575cf95bd039fe021766a6090dcf6280aa",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOrdinaryQuotient": "7a059dd5001bdde4c8efe76fd05a5037ce89c5d0e1645fc2b8597d7bd4e16ce6",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidencePowerWindow": "20e44115323851c49d3c04e1e329721df8ba58e6d293c2e65937433941f08491",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceSignedQuotient": "d8a68192bb0874aa68f1d2ae77e1a4860c889fab0ae8f6e219be047919e14a37",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IntegralShortCancel": "e673f44e30aba0d2ec038b0879c569abec9f486dc87bd73a41b0ca292a905b44",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedChecked": "fb8ec4946fbf2c379d921bef717dc99aec141476f66f2eb168372fc48c340a8a",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedTailRead": "ee63debab0dae01f84b8f8950e5e66266ccf557ecca3c82bbc85fe52468500f2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedThreeData": "24e3ae711a770157d27ee2b2e3349ee0aebb2ad2f008d1940d7d728aa55ee1f1",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedTwoData": "fda3bc6e8ded3d80d4cea0ce9a7340deae3c94e365d80da2791f222b696400f2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedZeroData": "0a88e3a578ceec49840f1825cb84ebe9eebb44cd7c7a7784b31714c98ea7a01f",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedChecked": "22c5e47b60e69bc052e3fc26166a258121cda9c5fc86c24c03650b5371b95c60",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTailRead": "c01ef64c46b8f7f842d5db17fee87c4d83b5c539cdbd9ae249cc3165d4c02645",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedThreeData": "4f7ed217fbfdff727229c998e3bfd4472bd8af73d46c7290da30cf9a14134d0c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTwoData": "b8c1432c4ca2c091de95ebeae30dddb52af0b5daa3931c034a1ba41142fc878f",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedZeroData": "d653f8cb1b7bda85c4b360e6b411aff094d52b024f39636a95ccab4c5273093e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneData": "de8e7aadcade981791ed56da3045f4c043a84dd3803784e9e1eb5141146bf5ed",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftOneData": "604836aa4efafced527172cc5e4a58122dded26902d7edd0f10620266b0c8261",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectOneData": "f9d91da75be54da84c70963a7a6b9777efc8f5fdda738a7e4d613d79d6512c14",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixDefectChecked": "3aaee0e56a8ffb725f67e106185fd386156d14a864b45f4b33fd058ae1b32939",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixFinalTailData": "1d13207448ded02dd88a9eed87609d193411cd79e916102db942e43606f43fae",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked": "bd4a542762cd7a16d2a6cde7d9ac3e6aea5ec0c78637d07d5b8a16b52f96e898",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTailRead": "e5bdb200a145b0ba9202d998a3ddbc7d010e80f98c52e0cbe043c947003bb341",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedThreeData": "14109a74abde58828507415cf2b030b859d8a5e7fd679c93e8099fc5d7b17256",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTwoData": "e6f9a2592dcc86e14a3d2472a699f6e4fb6802e45db79e18d00c2bf9d702b9c4",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedZeroData": "74332ce7b5d4f88fc1380403780bc61b0af0413e669d858f37300186c3b5600d",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneData": "624c59d2e5a244472ef63fee4ca0c0f34a85722fd5c66d16283a01b4c03f599b",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3SuffixFromPaidTapes": "15a5758e4641c149719912fa1c6a402bde0d68b27c4fa28753bbd675f8cce5fc",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "SDIRK8CleanOpeningArchiveQ0Factor": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "SDIRK8CleanOpeningArchiveVerticalCenter2Suffix": "b4361ed6d6f3578065197e98d44c8b06a102112b33a10e695c79d4457922d3f9"
}
SELECT = "w0-i3-signed-width16"
WIDTH = 16
INPUT_BYTES = 440912
MAX_FILE = 65536
MAX_OUTPUT = 16384
BITS = 20480
MAX_PRODUCTS = 1100000
MARKS = ((1, 2), (0, 2), (0, 1))
COMPARISONS = {"cubic": 3, "quintic": 3, "heads": 6, "E": 3, "O": 3,
               "A": 3, "Z": 3, "signed_terms": 3, "total": 1}
MASS = (40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1)

REQUIRED = {
    "GradedIntegralWord": ["defmass(j:ℕ):ℕ:=40320/j.factorial"],
    OLD+"Incidence": ["defarchiveOpeningIndex(i:Fin4):Fin6:=⟨i.val,"],
    OLD+"VerticalCenter2Suffix": [
        "defomitThree(i:Fin3):Fin4:=⟨i.val,", "p(archiveOpeningIndex(omitThreei))",
        "deffirstMark(i:Fin3):Fin6:=![1,0,0]i", "defsecondMark(i:Fin3):Fin6:=![2,2,1]i"],
    OLD+"Q0Factor": [
        "|none::w,f,j=>readTerminalgwf(j+1)-g*readTerminalgwfj",
        "|somep::w,f,j=>(j+1:ℕ)*p.z*readTerminalgwf(j+1)-p.x*readTerminalgwfj"],
    OLD+"Brackets": [
        "defarchiveBeta(v:R):=1+2*v-v^2", "defarchiveFeed(v:R):=4*v-archiveBetav*(2-v)",
        "![2*(3*v-2)*(1+v)-2*archiveFeedv,-2*(3*v-2)*(2+v)+4*archiveFeedv,2*(3*v-2)-archiveFeedv]",
        "(-6*k-3*B*t1-2*t2*(B-1))*q+(6*k-2*t2*(B+1))*y"],
    OLD+"DividedRows": ["6*archiveBetav*archiveFeedv*f-archiveRearDvqy*e",
                       "6*archiveRearTvqy*f-archiveRearPWithoutBetavqy*e"],
    OLD+"Forward": ["(-6*a0)*q^3+(6*(a0-a1))*n*q^2+(3*a1-6*a2)*n^2*q+2*a2*n^3"],
    NS+"ScaledExterior": [
        "2*(V₃-d*V₂)", "-4*V₃+10*d*V₂-4*d^2*V₁",
        "V₃-4*d*V₂+5*d^2*V₁-2*d^3"],
    NS+"W0TapeInput": ["defquadraticW0Den:ℕ:=4*13^18", "lets:ℤ:=13^18![6*s,11*s,0,-s]",
                       "p.1*(↑(quadraticW0Den/p.2):ℤ)"],
    NS+"W0PaidBank": [
        "![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,"
        "quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]"],
    NS+"W0R0DenominatorPalette": ["(quadraticW0R0DenIndexjk).val+1", "defquadraticW0R0SmallDen:ℕ:=13^30"],
    NS+"W0R0CommonTargetRead": ["(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)"],
    NS+"W0R1TargetPalette": ["(quadraticW0R1DenIndexik).val+1",
                             "defquadraticW0R1SmallDen:ℕ:=quadraticW0R2SmallDen"],
    NS+"W0R2TargetPalette": ["(quadraticW0R2DenIndexik).val+1", "defquadraticW0R2SmallDen:ℕ:=13^29"],
    NS+"W0R1TargetRead": ["(quadraticStrippedCentreQ1i.succk).1*(13:ℤ)^(29-quadraticW0R1DenExponentik)"],
    NS+"W0R2TargetRead": ["(quadraticStrippedCentreQ2i.succk).1*(13:ℤ)^(29-quadraticW0R2DenExponentik)"],
    NS+"W0I3IncidenceOpeningQuotient": [
        "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R1SmallTape)",
        "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R2SmallTape)",
        "![⟨t*(4+o),2⟩,⟨t*(3+o),1⟩,⟨t*Q1,Q0⟩,⟨0,0⟩,⟨0,0⟩,⟨Q0-t*Q2,Q0⟩]",
        "![4+o,3+o,Q1]", "![4+o,-6+o,6-2*o]"],
    NS+"W0I3IncidencePowerWindow": ["quadraticTapeReadtz(quadraticTapePrefixwidth(quadraticW0PaidRemaindersi))"],
    NS+"TimeCarry": [
        "IntegerPolyRootReplay.eval(p0)t+IntegerPolyRootReplay.eval(p1)t*z+"
        "IntegerPolyRootReplay.eval(p2)t*z^2+IntegerPolyRootReplay.eval(p3)t*z^3",
        "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]"],
    NS+"I3ShortSuffixBudgets": [
        "![Lz*P,Lx*P,Lz*F,Lx*F]",
        "![B0,(1-4*g)*B0+g*(B1+B2),g*(1-4*g)*B1+g^2*B3]"],
    NS+"I3ShortOrdinarySuffixRows": [
        "(p5).z*F1-(p5).x*F0", "letH:=funj=>T(j+1)-g*Tj",
        "(x.x*(p5).z-x.z*(p5).x)*"],
    NS+"I3ShortRearGradeCoeffs": [
        "![d^5,d^4*p0,d^3*p1,d^2*p2,d*p3,p4]",
        "-12*T0-18*T1+48*T2+36*T3-36*T4+6*T5",
        "12*T0+14*T1-54*T2-28*T3+42*T4-10*T5",
        "-4*T0-6*T1+16*T2+16*T3-12*T4+2*T5",
        "g^2*T0*(mass(j+1):R)+g*T1*(mass(j+2):R)+2*T2*(mass(j+3):R)"],
    NS+"I3ShortRearGradeRows": [
        "c0*O-(c1*q+c2*y)*E",
        "6*(t0*q^2+t1*q*y+t2*y^2)*O-"
        "((-6*t0)*q^3+6*(t0-t1)*q^2*y+(3*t1-6*t2)*q*y^2+2*t2*y^3)*E",
        "archiveForwardPa(ni)x.z", "quadraticI3GradedZEdp(g*x.z)(x.z-x.x)"],
    NS+"I3ShortFactor": ["ni*(ordinaryPairpj).z-(ordinaryPairpi).z*nj"],
    NS+"I3ShortSignedScale": ["A0*Z1*Z2*W12-A1*Z0*Z2*W02+A2*Z0*Z1*W01"],
    NS+"W0I3IncidenceOrdinaryQuotient": [
        "leto:=z^3-9*z", "letS:=quadraticI3SuffixFromBandst(quadraticW0I3SuffixTapeBandstz)",
        "letV:=quadraticW0I3IncidencePowerRead16tz"],
    NS+"W0I3IncidenceSignedQuotient": [
        "quadraticI3SignedShort(funi=>(quadraticW0I3IncidenceTapeRowtzdi).x)"
        "(funi=>(quadraticW0I3IncidenceTapeRowtzdi).z)(quadraticW0I3IncidenceTapeWedgetz)"]
}


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def compact(s):
    return "".join(s.split())


def pinned(repo):
    out = {}
    count = 0
    for key, expected in PINS.items():
        f = repo/(ROOT+key+".lean")
        need(f.is_file() and not f.is_symlink() and f.resolve() == f, "source path "+key)
        need(f.stat().st_size <= MAX_FILE, "source file byte cap "+key)
        raw = f.read_bytes()
        count += len(raw)
        need(len(raw) <= MAX_FILE and count <= INPUT_BYTES and sha(raw) == expected,
             "source pin "+key)
        out[key] = raw.decode("utf-8")
    need(count == INPUT_BYTES and len(out) == 58, "source pin count/byte ledger")
    for key, choices in REQUIRED.items():
        t = compact(out[key])
        need(all(x in t for x in choices), "stock formula anchor "+key)
    for arm in ("MiddleLeft", "MiddleLeftMass", "RightMass"):
        base = "quadraticW0I3"+arm
        c = compact(out[NS+"W0I3"+arm+"CombinedChecked"])
        r = compact(out[NS+"W0I3"+arm+"CombinedTailRead"])
        need(base+"FullTape"+base+"CombinedZeroRemainder"+base+"CombinedTwoRemainder"+
             base+"CombinedThreeRemainder" in c and "![r0,"+base+"OneRemainder,r2,r3]" in r,
             "canonical limb assembly "+arm)
    suffix = compact(out[NS+"W0I3SuffixFromPaidTapes"])
    need("quadraticI3SuffixBands"
         "(quadraticTapeReadtzquadraticW0I3MiddleLeftCheckedTape)"
         "(quadraticTapeReadtzquadraticW0I3MiddleLeftMassCheckedTape)"
         "(quadraticTapeReadtzquadraticW0I3RightMassCheckedTape)"
         "(quadraticTapeReadtzquadraticW0I3RightDefectPremixFinalTape)" in suffix,
         "canonical four operand order")
    return out


def after(text, anchor):
    need(text.count(anchor) == 1, "definition anchor "+anchor)
    return text.split(anchor, 1)[1].lstrip()


def first_vector(text, pre):
    need(text.startswith(pre), "leading vector marker")
    dept = 0
    for i in range(len(pre)-1, len(text)):
        c = text[i]
        if c == "[":
            dept += 1
        elif c == "]":
            dept -= 1
            if dept == 0:
                return compact(text[:i+1])
    raise SystemExit("unterminated vector")


def vector(text, pre, count):
    need(text.startswith(pre) and text.endswith("]"), "vector delimiters")
    text = text[len(pre):-1]
    s, p, start, vals = 0, 0, 0, []
    for i, c in enumerate(text):
        if c == "[":
            s += 1
        elif c == "]":
            s -= 1
        elif c == "(":
            p += 1
        elif c == ")":
            p -= 1
        elif c == "," and s == 0 and p == 0:
            vals.append(text[start:i])
            start = i+1
        need(s >= 0 and p >= 0, "unbalanced vector entry")
    vals.append(text[start:])
    need(s == 0 and p == 0 and len(vals) == count and all(vals), "vector arity")
    return vals


def choice(text, anchor, pre, count):
    return vector(first_vector(after(text, anchor), pre), pre, count)


class Count:
    def __init__(self, maximum, scope):
        self.maximum, self.products, self.bits, self.divisions = maximum, 0, 0, 0
        self.scope, self.stage = scope, "setup"

    def checked(self, x, cap=BITS, operand="arithmetic register"):
        q = abs(x).bit_length()
        if q > cap:
            raise SystemExit(f"integer register cap [{self.scope}/{self.stage}/{operand}]: {q} > {cap}")
        self.bits = max(self.bits, q)
        return x

    def product(self, a, b):
        self.products += 1
        need(self.products <= self.maximum, "scalar product cap")
        return self.checked(a*b)

    def division(self, a, b):
        self.divisions += 1
        need(b > 0 and self.divisions <= 60, "first power division cap")
        q, r = divmod(a, b)
        need(r == 0, "first power input denominator")
        return self.checked(q)


def atom(x, bits, c, operand):
    need(re.fullmatch(r"-?(?:0x[0-9a-f]{1,210}|0|[1-9][0-9]{0,3})", x) is not None,
         "integer token grammar")
    return c.checked(int(x, 0), bits, operand)


def fraction(x, c, operand):
    need(x.startswith("(") and x.endswith(")") and x.count(",") == 1, "fraction pair")
    n, d = x[1:-1].split(",")
    n, d = atom(n, 400, c, operand+"/numerator"), atom(d, 112, c, operand+"/denominator")
    need(d > 0, "positive data denominator")
    return n, d


def powers13(c):
    vals = [1]
    for _ in range(30):
        vals.append(c.product(13, vals[-1]))
    return vals


def transpose(rows, w):
    need(len(rows) == 4 and all(len(x) == w for x in rows), "signed input geometry")
    return tuple(zip(*rows)) + ((0, 0, 0, 0),)*(WIDTH-w)


def integer_list(text, length, keep, bits, c, limb):
    xs = vector(text, "[", length)
    return tuple(atom(x, bits, c, f"z^{limb}/time {j}") for j,x in enumerate(xs[:keep]))


def r_data(f, c, p13):
    inn = f[NS+"StrippedCentreData"]
    qs = choice(inn, "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=", "![", 3)
    desc = (("W0R0DenominatorPalette", "quadraticW0R0DenIndex", 30, 0, 16),
            ("W0R1TargetPalette", "quadraticW0R1DenIndex", 29, 1, 16),
            ("W0R2TargetPalette", "quadraticW0R2DenIndex", 29, 1, 15))
    opening = []
    for branch, (q, (src, name, length, shift, keep)) in enumerate(zip(qs, desc)):
        c.stage = f"opening Q{branch}"
        ind = choice(f[NS+src], f"def {name} : Fin {length}→Fin 4→Fin {length} :=", "![", length)
        target = vector(q, "![", 30)
        rows = []
        for j,(row, idx) in enumerate(zip(target[shift:shift+keep], ind[:keep]), shift):
            pairs = vector(row, "![", 4)
            idx = vector(idx, "![", 4)
            out = []
            for k,(pair, t) in enumerate(zip(pairs, idx)):
                op = f"z^{k}/original time {j}"
                num, den = fraction(pair, c, op)
                need(re.fullmatch(r"(?:0|[1-9][0-9]?)", t) is not None, "denominator palette index")
                e = int(t, 10)+1
                need(1 <= e <= length and p13[e] == den, "exact denominator palette")
                # For q1 and q2 this includes the cleared factor 13 on the paid 29 palette.
                out.append(c.checked(c.product(num, p13[30-e]), 512, op+"/denominator-cleared"))
            rows.append(tuple(out))
        opening.append(tuple(rows)+((0,0,0,0),)*(WIDTH-keep))
    return tuple(opening)


def v_data(f, c, p13, D):
    rows = choice(f[NS+"JetLiteral"], "def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=", "![", 18)
    sp = p13[18]
    v = [(c.product(6, sp), c.product(11, sp), 0, -sp)]
    for j,row in enumerate(rows[:15], 1):
        c.stage = f"V1/time {j}"
        xs = tuple(fraction(x, c, f"z^{k}") for k,x in enumerate(vector(row, "![", 4)))
        # Lexical bound: numerator bits + 70 - denominator bits, at most 192 here.
        v.append(tuple(c.checked(c.product(n, c.division(D, d)), 192, f"z^{k}/denominator-cleared")
                       for k,(n,d) in enumerate(xs)))
    out = [tuple(v)]
    # Exact selected-prefix maxima from the 16 slots' token lengths and leading hex digits.
    for name, bound in (("Square", 262), ("Cube", 332), ("Power4", 402), ("Power5", 473)):
        c.stage = "paid power "+name
        rs = choice(f[NS+"W0"+name],
                    f"def quadraticW0{name}Remainder : QuadraticTimeTapes :=", "![", 4)
        out.append(transpose([integer_list(x, 33, WIDTH, bound, c, k) for k,x in enumerate(rs)], WIDTH))
    return tuple(out)


def mid_data(f, c):
    out = []
    for arm, w in (("MiddleLeft", 15), ("MiddleLeftMass", 16), ("RightMass", 16)):
        c.stage = "paid middle "+arm
        rows = []
        for k,lab in enumerate(("CombinedZero", "One", "CombinedTwo", "CombinedThree")):
            key = "W0I3"+arm+lab
            txt = first_vector(after(f[NS+key+"Data"], "def quadratic"+key+"Remainder : ZP :="), "[")
            rows.append(integer_list(txt, w, w, 832, c, k))
        out.append(transpose(rows, w))
    c.stage = "paid middle frozen defect"
    rows = choice(f[NS+"W0I3RightDefectPremixFinalTailData"],
                  "def quadraticW0I3RightDefectPremixFinalTape : QuadraticTimeTapes :=", "![", 4)
    name = "quadraticW0I3RightDefectOneRemainder"
    need(rows[1] == name, "unchanged defect z^1 provenance")
    rows[1] = first_vector(after(f[NS+"W0I3RightDefectOneData"], "def "+name+" : ZP :="), "[")
    out.append(transpose([integer_list(x, 15, 15, 832, c, k) for k,x in enumerate(rows)], 15))
    return tuple(out)


def inputs(f, c):
    c.stage = "powers of 13, D and terminal masses"
    p13 = powers13(c)
    d = c.product(4, p13[18])
    need(d == 449821627807829572516, "live integer grade")
    dps = [1, d]
    for _ in range(2, 6):
        dps.append(c.product(dps[-1], d))
    fac = 1
    for i, m in enumerate(MASS):
        if i:
            fac = c.product(fac, i)
        need(c.product(fac, m) == 40320, "exact terminal mass")
    opened = r_data(f, c, p13)
    vv = v_data(f, c, p13, d)
    middle = mid_data(f, c)
    need(c.products == 302 and c.divisions == 60, "exact ingress arithmetic ledger")
    return dps, opened, vv, middle


ZERO = (0, 0, 0, 0)


class Jet:
    def __init__(self, basis, maxmul, maxscalar):
        self.basis, self.maxmul = basis, maxmul
        self.num_mul, self.num_scale = 0, 0
        self.c = Count(maxscalar, basis)
        self.zero = (ZERO,)*WIDTH

    def con(self, n):
        if type(n) is int:
            n = (n, 0, 0, 0)
        return (tuple(self.c.checked(x) for x in n),)+self.zero[1:]

    def shift(self, a, k=1):
        return self.zero[:k]+a[:WIDTH-k]

    def add(self, a, b):
        return tuple(tuple(self.c.checked(x+y) for x, y in zip(s, t))
                     for s, t in zip(a, b))

    def sub(self, a, b):
        return tuple(tuple(self.c.checked(x-y) for x, y in zip(s, t))
                     for s, t in zip(a, b))

    def add_many(self, values):
        out = self.zero
        for v in values:
            out = self.add(out, v)
        return out

    def scale(self, k, a):
        self.num_scale += 1
        need(self.num_scale <= 256, "linear scaling call cap")
        return tuple(tuple(self.c.product(k, x) if k and x else 0 for x in row) for row in a)

    def prod_many(self, values):
        out = values[0]
        for v in values[1:]:
            out = self.mul(out, v)
        return out

    def mul(self, a, b, w=WIDTH):
        self.num_mul += 1
        need(1 <= w <= WIDTH and self.num_mul <= self.maxmul, "short convolution call cap")
        if self.basis == "quartic":
            out = [[0]*7 for _ in range(w)]
            for i, arow in enumerate(a[:w]):
                for j, brow in enumerate(b[:w-i]):
                    u = out[i+j]
                    for r, x in enumerate(arow):
                        if x:
                            for s, y in enumerate(brow):
                                if y:
                                    u[r+s] = self.c.checked(u[r+s]+self.c.product(x, y))
            for u in out:
                for h in (6, 5, 4):
                    if u[h]:
                        u[h-2] = self.c.checked(u[h-2]+self.c.product(10, u[h]))
                        u[h-4] = self.c.checked(u[h-4]-u[h])
            return tuple(tuple(u[:4]) for u in out)+self.zero[w:]
        out = []
        for k in range(w):
            u = [0]*4
            for i in range(k+1):
                for r, x in enumerate(a[i]):
                    if x:
                        for s, y in enumerate(b[k-i]):
                            if y:
                                q = self.c.product(x, y)
                                f = (1, 2, 3, 6)[r&s]
                                if f != 1:
                                    q = self.c.product(f, q)
                                u[r^s] = self.c.checked(u[r^s]+q)
            out.append(tuple(u))
        return tuple(out)+self.zero[w:]


def quartic_to_biquad(a, c):
    return tuple((c.checked(u+c.product(5,w)), c.checked(v+c.product(11,x)),
                  c.checked(v+c.product(9,x)), c.product(2,w)) for u,v,w,x in a)


def forms_ops(o, dps, powers, cs, bs):
    def graded(weights, d):
        need(len(weights) == d+1 and d in (3,5), "graded weight degree")
        return o.add_many([o.con(o.c.product(weights[0], dps[d]))] +
            [o.scale(o.c.product(weights[k], dps[d-k]), powers[k-1]) for k in range(1,d+1)])
    h = tuple(graded(w, 3) for w in cs)
    C = tuple(graded(w, 5) for w in bs)
    t2, t1, t0 = o.shift(h[0],2), o.shift(h[1]), o.scale(2,h[2])
    T = tuple(o.add_many((o.scale(MASS[j+1],t2), o.scale(MASS[j+2],t1), o.scale(MASS[j+3],t0)))
              for j in range(6))
    return h, C, T


def geometry(o, opened, omega):
    q0, q1, q2 = opened
    n0, n1 = o.add(o.con(4), omega), o.add(o.con(3), omega)
    p = ((o.shift(n0), o.con(2)), (o.shift(n1), o.con(1)), (o.shift(q1), q0))
    p5 = (o.sub(q0, o.shift(q2)), q0)
    return p, p5, (n0, n1, q1), (n0, o.add(o.con(-6), omega),
                                    o.sub(o.con(6), o.scale(2, omega)))


def linear(o, a):
    return o.sub(a, o.scale(4, o.shift(a)))


def head_quartic(o, T, mid, p, p5):
    o.c.stage = "suffix bands"
    lx, lz, P, F = mid
    b0, b1 = o.mul(lz,P), o.mul(lx,P,15)
    b2, b3 = o.mul(lz,F,15), o.mul(lx,F,14)
    S = (b0, o.add(linear(o,b0),o.shift(o.add(b1,b2))),
         o.add(o.shift(linear(o,b1)),o.shift(b3,2)))

    def suffix(U, j):
        return o.add(o.sub(o.scale(o.c.product(j+1,j+2),o.mul(S[0],U[j+2])),
                           o.scale(j+1,o.mul(S[1],U[j+1]))), o.mul(S[2],U[j]))

    o.c.stage = "shared suffix heads"
    H = tuple(o.sub(T[j+1],o.shift(T[j])) for j in range(5))
    use = tuple(suffix(T,j) for j in range(4))
    hop = tuple(suffix(H,j) for j in range(3))
    e, f = [], []
    for i, (i1,i2) in enumerate(MARKS):
        o.c.stage = f"ordinary E/O row {i}"
        x,z = p[i1]
        y,w = p[i2]
        zz, zx, xx = o.mul(z,w), o.add(o.mul(z,y),o.mul(x,w)), o.mul(x,y)

        def finish(U,j):
            return o.add(o.sub(o.scale(o.c.product(j+1,j+2),o.mul(zz,U[j+2])),
                               o.scale(j+1,o.mul(zx,U[j+1]))), o.mul(xx,U[j]))

        e.append(o.sub(o.mul(p5[1],finish(use,1)),o.mul(p5[0],finish(use,0))))
        g = o.sub(o.mul(p[i][0],p5[1]),o.mul(p[i][1],p5[0]))
        f.append(o.mul(g,finish(hop,0)))
    return tuple(e), tuple(f)


def head_biquad(o, T, mid, p, p5):
    o.c.stage = "raw suffix marks"
    lx,lz,P,F = mid
    p3 = (o.shift(lx), lz)
    p4 = (o.add(linear(o,P),o.shift(F)), P)

    def mark(pair, samples):
        a,b = pair
        return tuple(o.sub(o.scale(j+1,o.mul(b,samples[j+1])),o.mul(a,samples[j]))
                     for j in range(len(samples)-1))

    H = tuple(o.sub(T[j+1],o.shift(T[j])) for j in range(5))
    S, R = mark(p3,mark(p4,T)), mark(p3,mark(p4,H))
    e, f = [], []
    for i, (i1,i2) in enumerate(MARKS):
        o.c.stage = f"ordinary E/O row {i}"
        before = mark(p[i1],mark(p[i2],S))
        e.append(mark(p5,before)[0])
        after = mark(p[i1],mark(p[i2],R))
        scale = o.sub(o.mul(p[i][0],p5[1]),o.mul(p5[0],p[i][1]))
        f.append(o.mul(after[0],scale))
    return tuple(e), tuple(f)


def cubic_params(o,h):
    a,b,c = h
    return (o.scale(-6,a), o.scale(6,o.sub(a,b)),
            o.sub(o.scale(3,b),o.scale(6,c)), o.scale(2,c))


def bracket(o, C, q, y, e, f):
    return o.sub(o.mul(C[0],f),o.mul(o.add(o.mul(C[1],q),o.mul(C[2],y)),e))


def cubic_direct(o,x,y,x2,y2):
    return (o.mul(x2,x),o.mul(x2,y),o.mul(x,y2),o.mul(y2,y))


def dots(o, co, mon):
    return o.add_many(o.mul(c,m) for c,m in zip(co,mon))


def az_quartic(o,h,C,e,f,p,n,forward):
    A,Z = [],[]
    hc, fc = cubic_params(o,h), cubic_params(o,forward)
    for i,((x,z), nn, ee, ff) in enumerate(zip(p,n,e,f)):
        o.c.stage = f"ordinary A/Z row {i}"
        q, y = o.shift(z), o.sub(z,x)
        q2, y2 = o.mul(q,q),o.mul(y,y)
        z2, n2 = o.mul(z,z),o.mul(nn,nn)
        zz = o.sub(o.scale(6,o.mul(dots(o,h,(q2,o.mul(q,y),y2)),ff)),
                   o.mul(dots(o,hc,cubic_direct(o,q,y,q2,y2)),ee))
        aa = o.mul(dots(o,fc,cubic_direct(o,z,nn,z2,n2)), bracket(o,C,q,y,ee,ff))
        A.append(aa)
        Z.append(zz)
    return tuple(A),tuple(Z)


def az_biquad(o,h,C,e,f,p,n,forward):
    def h2(c,x,y):
        r = o.add(o.mul(c[0],x),o.mul(c[1],y))
        return o.add(o.mul(r,x),o.mul(c[2],o.mul(y,y)))

    def h3(c,x,y):
        r = o.add(o.mul(c[0],x),o.mul(c[1],y))
        yy = o.mul(y,y)
        s = o.add(o.mul(r,x),o.mul(c[2],yy))
        return o.add(o.mul(s,x),o.mul(c[3],o.mul(yy,y)))

    A,Z = [],[]
    hc,fc = cubic_params(o,h),cubic_params(o,forward)
    for i,((x,z),nn,ee,ff) in enumerate(zip(p,n,e,f)):
        o.c.stage = f"ordinary A/Z row {i}"
        q,y = o.shift(z),o.sub(z,x)
        Z.append(o.sub(o.mul(ff,o.scale(6,h2(h,q,y))),o.mul(ee,h3(hc,q,y))))
        A.append(o.mul(bracket(o,C,q,y,ee,ff),h3(fc,z,nn)))
    return tuple(A),tuple(Z)


def literal_stencils(c):
    def add(x,y,neg=False):
        ans = list(x)+[0]*max(0,len(y)-len(x))
        for i,v in enumerate(y):
            ans[i] = c.checked(ans[i]-v if neg else ans[i]+v)
        return ans

    def scale(k,x):
        return [c.product(k,v) for v in x]

    def mul(x,y):
        n = len(x)+len(y)-1
        need(n <= 6, "independent stencil degree")
        ans = [0]*n
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                ans[i+j] = c.checked(ans[i+j]+c.product(u,v))
        return ans

    beta = [1,2,-1]
    feed = add([0,4],mul(beta,[2,-1]),True)
    r = [-2,3]
    h0 = add(scale(2,mul(r,[1,1])),scale(2,feed),True)
    h1 = add(scale(-2,mul(r,[2,1])),scale(4,feed))
    h2 = add(scale(2,r),feed,True)
    q0 = scale(6,mul(beta,feed))
    q1 = add(add(scale(-6,feed),scale(3,mul(beta,h1)),True),
             scale(2,mul(h2,add(beta,[1],True))),True)
    q2 = add(scale(6,feed),scale(2,mul(h2,add(beta,[1]))),True)
    return (h0,h1,h2),(q0,q1,q2)


def route_q(o, dps, opened, powers, mid):
    o.c.stage = "graded rear coefficients and terminal heads"
    H,C,T = forms_ops(o,dps,powers,((0,0,-2,2),(0,-4,10,-4),(-2,5,-4,1)),
                       ((-12,-18,48,36,-36,6),(12,14,-54,-28,42,-10),(-4,-6,16,16,-12,2)))
    p,p5,n,fw = geometry(o,opened,o.con((0,-9,0,1)))
    E,O = head_quartic(o,T,mid,p,p5)
    o.c.stage = "ordinary A/Z coefficients"
    A,Z = az_quartic(o,H,C,E,O,p,n,fw)
    o.c.stage = "opening wedges"
    w = tuple(o.sub(o.mul(n[j],p[k][1]),o.mul(p[j][1],n[k]))
              for j,k in MARKS)
    o.c.stage = "signed short incidence"
    term = tuple(o.prod_many((A[i],Z[j],Z[k],w[i])) for i,(j,k) in enumerate(MARKS))
    I = o.add(o.sub(term[0],term[1]),term[2])
    return dict(zip(COMPARISONS,(H,C,T,E,O,A,Z,term,(I,))))


def route_b(o, dps, opened, powers, mid):
    o.c.stage = "independent graded stencils and terminal heads"
    cs,bs = literal_stencils(o.c)
    H,C,T = forms_ops(o,dps,powers,cs,bs)
    p,p5,n,fw = geometry(o,opened,o.con((0,2,0,0)))
    E,O = head_biquad(o,T,mid,p,p5)
    o.c.stage = "ordinary A/Z coefficients"
    A,Z = az_biquad(o,H,C,E,O,p,n,fw)
    o.c.stage = "determinant columns and signed short incidence"
    y = tuple(o.mul(nn,z) for nn,z in zip(n,Z))
    w = tuple(o.mul(s[1],z) for s,z in zip(p,Z))
    term = tuple(o.mul(A[i],o.sub(o.mul(y[j],w[k]),o.mul(y[k],w[j])))
                 for i,(j,k) in enumerate(MARKS))
    I = o.add(o.sub(term[0],term[1]),term[2])
    return dict(zip(COMPARISONS,(H,C,T,E,O,A,Z,term,(I,))))


def compare(a,b,c):
    result = {}
    for name, num in COMPARISONS.items():
        c.stage = "cross-check "+name
        need(len(a[name]) == len(b[name]) == num, "comparison window count "+name)
        numslots = 0
        for x,y in zip(a[name],b[name]):
            need(len(x) == len(y) == WIDTH and quartic_to_biquad(x,c) == y,
                 "independent circuit disagreement "+name)
            numslots += WIDTH*4
        result[name] = numslots
    need(sum(result.values()) == 1792, "fixed comparison coverage")
    need(all(i == ZERO for i in a["total"][0]) and all(i == ZERO for i in b["total"][0]),
         "nonzero characteristic-zero incidence")
    return result


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--repo",required=True)
    p.add_argument("--out",required=True)
    p.add_argument("--selector",choices=(SELECT,),required=True)
    args = p.parse_args()
    repo = Path(args.repo).resolve(strict=True)
    out = Path(args.out)
    need(repo.is_dir() and out.is_absolute() and not out.exists() and not out.is_symlink()
         and out.parent.resolve(strict=True) == out.parent, "fresh exact output required")
    f = pinned(repo)
    ip,bp = Count(320,"input"),Count(4096,"basis conversion")
    D, Q, V, M = inputs(f,ip)
    bp.stage = "omega"
    omega = quartic_to_biquad(((0,-9,0,1),),bp)
    need(omega == ((0,2,0,0),), "original oriented omega conversion")
    def conv(x, group):
        bp.stage = "input rebase "+group
        return tuple(quartic_to_biquad(v,bp) for v in x)
    q,b = Jet("quartic",187,435000),Jet("parity",194,625000)
    qa = route_q(q,D,Q,V,M)
    ba = route_b(b,D,conv(Q,"openings"),conv(V,"powers"),conv(M,"middle"))
    comparisons = compare(qa,ba,bp)
    need(q.num_mul == 187 and b.num_mul == 194, "fixed short convolution ledger")
    meters = (ip,bp,q.c,b.c)
    need(sum(c.products for c in meters) <= MAX_PRODUCTS and sum(c.divisions for c in meters) == 60,
         "arithmetic cap and invariant")
    need(bp.products == 2564, "fixed coordinate conversion ledger")
    result = {
        "status":"PASS", "selector":SELECT,"scope":"exact sanity only, not a kernel certificate",
        "generator_sha256": sha(Path(__file__).read_bytes()), "source_commit_anchor": PIN_ANCHOR,
        "source_pins": PINS, "source_bytes": INPUT_BYTES,
        "retained_time_slots":WIDTH, "input_power_count":len(V), "input_signed_slots":756,
        "input_scalar_products": ip.products, "basis_compare_scalar_products":bp.products,
        "quartic": {"convolutions":q.num_mul,"linear_calls":q.num_scale,"products":q.c.products},
        "biquadratic": {"convolutions":b.num_mul,"linear_calls":b.num_scale,"products":b.c.products},
        "scalar_products":sum(c.products for c in meters), "max_register_bits":max(c.bits for c in meters),
        "exact_input_divisions":ip.divisions, "packed_products":0,
        "exact_matches_by_checkpoint":comparisons, "integral_zero_slots_by_route":[64,64]
    }
    receipt = (json.dumps(result,sort_keys=True,indent=2)+"\n").encode("ascii")
    need(len(receipt)<=MAX_OUTPUT, "receipt byte cap")
    os.mkdir(out,mode=0o700)
    with (out/"receipt.json").open("xb") as f:
        f.write(receipt)
    print(sha(receipt))


if __name__ == "__main__":
    main()
