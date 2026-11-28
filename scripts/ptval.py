import fxbnb as F
from psi_check import Psi
from mpmath import mpf
import random
ONE=F.ONE
for _ in range(6):
    n=random.randint(3,100); b=random.randint(0,(n-3)//2); a=random.randint(b+2,n-b-1); t=random.randint(1,n-a-b)
    fx=lambda q: (q*ONE//n, -((-q*ONE)//n))
    v=F.psi(fx(b),fx(a-b),fx(t),fx(1))
    print(n,a,b,t, v[0]/ONE, v[1]/ONE, Psi(mpf(b)/n,mpf(a-b)/n,mpf(t)/n,mpf(1)/n))
