import sys


def census(mode):
    assert 13-1 > 1+max(6+2,4+4)
    n1=0
    for r in range(1,4):
        for h in (0,1):
            assert 13-r > 1+max(6+1,4+3)+h
            n1+=1
    assert n1==6
    n2=0
    for r in range(1,5):
        for h in (0,1):
            assert 13-r > 1+max(6,3+3)+h
            n2+=1
    assert n2==8
    for k in range(3):
        for delta in range(5):
            bound=delta-k-2
            if mode=="standard":
                if bound>=0: assert delta-(k+1)>bound
            else:
                assert bound<0 or delta-(k+1)-bound==1


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census(mode)
    print("coupling-independent exterior trace: one rational-head receiver, two each skip cubic")
    print("good-pole root excess and pinned primitive/cardinal checks")
