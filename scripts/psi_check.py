# Check the exact divided-difference identity E* = sqrt(n)*(a-b-1)*Psi(beta,Delta,tau,eps).
from mpmath import mp, mpf, sqrt
mp.dps=50
def f(x,y): return sqrt(mpf(x*x+y*y)/(x+y-2))
def Estar(n,a,b,t):
    R=n-a-b
    pair=(a-1)*(b+1)*f(n-a+1,n-b-1)-(a*b*f(n-a,n-b) if b else 0)
    phi=lambda s: s*f(n-s,n-t) if s else mpf(0)
    return R*(phi(a-1)+phi(b+1)-phi(a)-phi(b))+pair
def Psi(be,De,ta,ep):
    al=be+De; de=De-ep; Y=1-ta; e=Y-2*ep; K=e*e+Y*Y
    U=lambda X: X+e
    s=lambda X: sqrt((X*X+Y*Y)/U(X))
    hd=lambda X1,X2: 1-K/(U(X1)*U(X2))
    sd=lambda X1,X2: hd(X1,X2)/(s(X1)+s(X2))
    P1=1-be-ep; P2=1-be; Q1=1-al; Q2=1-al+ep
    sP=s(P1)+s(P2); sQ=s(Q1)+s(Q2)
    hdd=K*(U(Q1)+U(Q2)+de)/(U(P1)*U(P2)*U(Q1)*U(Q2))
    C2=sd(P1,Q1)+sd(Q1,Q2)-be*(hdd/sP-hd(Q1,Q2)*(sd(P1,Q1)+sd(P2,Q2))/(sP*sQ))
    m=be+De/2; c=(1-m)**2; A=1/(1-m-ep); d0=De/2-ep; W1=d0*d0; W2=(De/2)**2
    r1=sqrt(A*(c+W1)); r2=sqrt(A*(c+W2))
    P2t=r1-(m*m-W2)*A/(r1+r2)
    return (1-al-be)*C2+P2t
import random
mx=0
for _ in range(2000):
    n=random.randint(3,300); b=random.randint(0,n//2); 
    if n-2*b-2<1: continue
    a=random.randint(b+2,n-b-1); R=n-a-b; t=random.randint(1,R)
    E=Estar(n,a,b,t); P=Psi(mpf(b)/n,mpf(a-b)/n,mpf(t)/n,mpf(1)/n)*sqrt(n)*(a-b-1)
    mx=max(mx,abs(E-P)/abs(E))
print("max rel err",mx)
