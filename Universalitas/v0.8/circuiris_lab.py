import math, json, hashlib, argparse
from fractions import Fraction as F
from itertools import product

def run(J=None):
    f=141.7001; c=299792458; hb=1.054571817e-34; G=6.67430e-11
    phi=(1+math.sqrt(5))/2
    Jcal=(2*math.pi*f)**2*hb*G/c**5
    predict=lambda j: math.sqrt(c**5/(hb*G)*j)/(2*math.pi)
    if J is not None and (not math.isfinite(J) or J<=0): raise ValueError('J must be finite and positive')
    transport=0
    for i,j in product(range(-20,21),repeat=2):
        v,w=i/4,j/4; p=math.exp((v-w)/2)
        assert math.isclose(p*p*math.exp(-v),math.exp(-w),rel_tol=1e-12)
        assert math.isclose(p*math.exp((w-v)/2),1,rel_tol=1e-12)
        transport+=1
    N=400; lam=[0.]*(N+1)
    for p in range(2,N+1):
        if all(p%d for d in range(2,math.isqrt(p)+1)):
            k=p
            while k<=N: lam[k]=math.log(p); k*=p
    g=lambda v: math.exp(-v*v/4)
    bilateral=math.fsum(lam[n]/math.sqrt(n)*(g(math.log(n))+g(-math.log(n))) for n in range(2,N+1))
    unilateral=2*math.fsum(lam[n]/math.sqrt(n)*g(math.log(n)) for n in range(2,N+1))
    assert math.isclose(bilateral,unilateral,rel_tol=1e-14)
    rows=[]
    for d in [.2,1,3.5,12,50]:
        a=min(d,.65*d*(1+.1*math.tanh(d))); r=d-a
        assert 0<=r<=d
        rows.append(dict(d=d,absorption=a,residual=r,below_reference=r<=1.25))
    exact=0
    for d,a in product(range(101),repeat=2):
        if a<=d:
            assert 0<=F(d-a,10)<=F(d,10); exact+=1
    out=dict(reference_Hz=f,J_calibrated=Jcal,frequency_reconstructed=predict(Jcal),external_J=J,external_frequency=None if J is None else predict(J),external_provenance='not verified',transport_cases=transport,absorption_exact_cases=exact,prime_cutoff=N,prime_bilateral=bilateral,prime_double_unilateral=unilateral,absorption=rows)
    out['sha256_payload']=hashlib.sha256(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--J',type=float); a=p.parse_args(); print(json.dumps(run(a.J),indent=2,sort_keys=True))
