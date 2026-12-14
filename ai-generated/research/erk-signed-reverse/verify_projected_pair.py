"""Regenerate and independently verify projected tableaux and denominator pairs."""
import argparse
import json
from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
from subprocess import check_output, run
from sys import executable
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
# (order, stages) -> (common denominator, SHA256 of deterministic JSON) by grid.
PAIRS = {
    (13, 28): [
        (63108149635365825844864236060394560000000,
         "878e5e7ebe6f513aeaa3fec31579859da0dd31fc41f38adb3ae4e1ca2c6fd4cf"),
        (76728555216729869827296596299340936819165568000000,
         "fe5fbf8b932c6614e0750c185179108fa10c82fbd595137ca7cfbe47b634dc8f"),
    ],
    (14, 31): [
        (834155253846235310480960446874856960000,
         "d69824d260ec40a215ef5813fd4fad3ca2e2dc41aa177a5b79be540098aa0bb3"),
        (1682474566943325550559387075745862069900800000,
         "6bd6f8f2c8bcbc5014a47116ebe66782444111565b9da2280d8a451dc4acbaf9"),
    ],
    (15, 37): [
        (2585325929069006626140693491393902192797567859696439463692308732934063431876555101766078265434026298068206922687091323394284498247191522426168330560703497341483302739650349605497826344143319633798096486400000,
         "09117297c8bbc3d285ddaa5a4adb6dabab634cc9be9daf090c602949104506df"),
        (588011082665403139620560920640591989803636354145524200370672340330218611713590283393712892850553267314403050179394959558451173604411951668125704726789338890489487792321331200000,
         "058ca340a019a357585b7cb80ade0635b49e0b2d98877ba7d5d02f7bc88e57da"),
    ],
    (16, 43): [
        (61664925719889062383132308110281935619675385611214830632960000000,
         "4b5ae1f849eaa73bb2f3b69678c2646b83f873d3188f2900fe9ee19c5cc4622c"),
        (114100673175893116903794404605640673962856690298333593600000000,
         "0c5a031b3dbe6695131096b519a17865c0c158897dbcf63aed744857f6a37d7d"),
    ],
    (17, 49): [
        (1854932731492026776979746842335291870093292325791880120315267927242561596628992000000000,
         "0bac76f8e27b3ee5a8f4fcce747687b4c8aafa2771dbe49d78fbfe6d87832c73"),
        (15029634939491713939364399005646621178033470356360008255086177296666801920987487149469605888000000000,
         "f3b01003acbe2d12516108f065c01614723aedb79a43c7d6f5d58d2f34ba04dd"),
    ],
    (18, 56): [
        (4523404278895059064305264512333743930602047722497050017204140998400000000000000,
         "115ba0c7e9c6e912732a7889bbcb0614059ae4b6d38a488dfe6ff8e28e0fc470"),
        (272669567677697179322215633231397302333834230040484101510188923234304000000000,
         "7ba964d467b77334eda543f06603240dfea29053f336501cae5c7abe3e4a5390"),
    ],
    (19, 63): [
        (4480011630272987496937283912660941527184520610312249174371674967185165018043475147734315719085908916781901757831456280023040000000000,
         "186428cdaae20529bd0e2aec57225a16ec87721e738a60a4384aa952c0fc27bd"),
        (69222940042282104697255431158497297376161507106665419198821961231790465021739566733602287764270222310422966261616181248000000000,
         "36c3d6729d798e103c4de4ba3df14035ceb132e4f95bddfd98db30585d2bec53"),
    ],
    (20, 69): [
        (13206343688304439613159382754451785689605688278583290530111421583375646799847799645108224606732288000000000,
         "5a5acd00493a55ad2cb14b5c3edbf5f014810f36402ce76370efb1c1e6b524cd"),
        (16185306086439707478633887221637837984111986555427926850498484061694753931608064000000000,
         "1c03d48d0fc7fcb5db49f7b2cc26e8b8ce06eb0901d9cdda72c885f5a56bd64b"),
    ],
}
UNIFORM = {
    16: (1048429887298365719347200000000,
         "6cb0110e407c80b997c8d4319fb637980cd1f9b45e55fe1860d175838fa65958"),
    17: (771571778531264815104000000000,
         "05128e5d98bb97a8e281ce62e0c4ca6eb433cc63bf42f5d43712a60ac46e2bbd"),
}
# Tall and bush order-17 normalized defects; entry zero is the 44-stage literal.
DEFECTS_17 = [
    ("-3090239331421408601088967/641520000", "-5164019/52999225344"),
    ("-1154777320489/5832000", "4467163/9906778275840"),
    ("-114577893616619/306180000", "-414949/6677902393344"),
]


# Normalized defects at grade p+1: a root with a bush of order min(p-6,12)
# and the remaining children leaves, then the full bush. Index by grid as above.
GRAFT_DEFECTS = {
    17: [
        ("-20601080012223434302531470402623946814895983843831191095318210186581/100266007590862848000",
         "-441713/619173642240"),
        ("-8937502503112669/225237559452114301747200", "70327/1238347284480"),
        ("-328474111270146883/7604895930945692604825600", "224935097/1505211124285440"),
    ],
    18: [
        None,
        ("53307156073453/2501129323929600000", "-53127107/2309658624000"),
        ("-72172611346463/12267840928764395520000", "1772705/124825406275584"),
    ],
    19: [
        None,
        ("93705031065035884519/22174121558653575245070336000", "-213309881/15119477335130112"),
        ("12876953134731639467/3734588894089023199169740800", "-433879045/30238954670260224"),
    ],
    20: [
        None,
        ("15175984234559593/1379476920893535210700800", "-438993443/55903949810565120"),
        ("56366856960043243/695937090401763065856000", "-51581521/1035258329825280"),
    ],
}


def replay(path, options):
    for (p, s), rows in PAIRS.items():
        if options.order is not None and options.order != p:
            continue
        tag = f"{p}-factorial-{s+1}"
        witness = BASE / f"order-{tag}" / f"witness-{tag}.json"
        cases = list(enumerate(rows, 1))
        if p in UNIFORM:
            cases.insert(0, (0, UNIFORM[p]))
        for grid, (den, digest) in cases:
            selection = ["--grid", str(grid)] if grid else []
            body = check_output([executable, "-B", BASE / "projected_middle.py",
                                 str(p), *selection])
            if sha256(body).hexdigest() != digest:
                raise ValueError(f"unexpected literal at order {p}, grid {grid}")
            path.write_bytes(body)
            if p >= 15:
                if p <= 16:
                    first = []
                    for _ in range(p):
                        first = [first]
                    if p == 15:
                        t, b = "-491920/3", "-3008807/259044065280"
                    else:
                        t, b = DEFECTS_17[grid]
                else:
                    k = min(p-6, 12)
                    first = [[[]]*(k-1)]+[[]]*(p-k)
                    t, b = GRAFT_DEFECTS[p][grid]
                witness = path.with_name("next.json")
                second = [[[]]*8]+[[]]*6 if p == 15 else [[]]*p
                witness.write_text(json.dumps([[first, t], [second, b]]))
            mode = "--span" if options.span or p >= 15 else "--all"
            localized = ["--localized-at", str(den)] if grid else []
            if not grid and (factorial(p)**4 % den or
                             str(den) != json.loads(body)["coefficient_common_denominator"]):
                raise ValueError("unexpected uniform denominator")
            run([executable, "-B", BASE / "verify.py", str(p), mode,
                 "--stages", str(s if grid else s+1), "--literal", path,
                 "--witness", witness, *localized], check=True)
        common = gcd(*(d for d, _ in rows))
        if factorial(p)**4 % common:
            raise ValueError(f"uncovered denominator at order {p}")
        print(f"order {p}, {s} stages: denominator gcd {common} divides ({p}!)^4",
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=sorted(p for p,_ in PAIRS))
    parser.add_argument("--span", action="store_true", help="use exact spans at all orders")
    with TemporaryDirectory() as work:
        replay(Path(work) / "tableau.json", parser.parse_args())
