from fractions import Fraction as F
from itertools import product
v=[F(i,3) for i in range(-6,7)]
n=0
for p,z,P,D in product(v,v,v,v):
    if not p: continue
    R=(p*z)**2
    S=max(0,P-D)
    assert R>=0 and S>=0
    assert (R+S==0)==(z==0 and P<=D)
    assert (1/(1+R+S)>=F(999999,1000000))==(R+S<=F(1,999999))
    n+=1
print(f"{n} exact rational cases passed")
