from holdout import *
base=Path(__file__).resolve().parent
metrics=json.loads((base/'refined-scores.json').read_text())
for m,(A,b) in methods.items():
    b=np.array(b,float);A=np.array(A,float);s=len(b)
    ab=np.abs(b);aa=np.abs(A)
    terms=np.cumsum(b)
    # model exact f(y) constant; independent unit-variance relative error on individual
    # products and nontrivial partial sums and on final scale h.
    b_nonzero=b[b!=0];partial=np.cumsum(b_nonzero)[1:]
    rms=float(np.sqrt(b_nonzero@b_nonzero+partial@partial+1))
    rms2=float(np.sqrt(b_nonzero@b_nonzero+partial@partial+1+np.sum(b_nonzero*b_nonzero)))
    # path majorant with L2 combination of propagated independent bounded slope defects
    # forward triangular inverse of I-|A|, norm of row of output amplification
    path=ab@np.linalg.inv(np.eye(s)-aa)
    metrics[m].update(weightL2=float(np.linalg.norm(b)),weightLinf=float(max(ab)),sumRMS=rms,sumRMSWithCoef=rms2,sumWorst=float(sum(ab)+sum(abs(partial))+1),pathL2=float(np.linalg.norm(path)),pathLinf=float(max(path)),firstPathMoment=float(2*ab@aa@np.ones(s)))
(base/'refined-scores.json').write_text(json.dumps(metrics,indent=2))
