from sympy import *
n,b,D,e,sq,a1,a2,a3,a4,r1,r2,C,Pt=symbols('n beta Delta epsilon sq a1 a2 a3 a4 r1 r2 C2E PtE')
d=D-e
L=(n-n*(b+D)-n*b)*((n*(b+D)-1)*sq*a4+(n*b+1)*sq*a1-n*(b+D)*sq*a3-n*b*sq*a2) + ((n*(b+D)-1)*(n*b+1)*sq*r1 - n*(b+D)*(n*b)*sq*r2)
Rr=sq*(n*D-1)*((1-(b+b)-D)*C+Pt)
Cr=(b+d)*a4+(b+e)*a1-(b+d+e)*a3-b*a2 - e*d*C
m=b+D/2; d0=D/2-e
Pa=(m**2-d0**2)*r1-(m**2-(D/2)**2)*r2 - e*(2*d0+e)*Pt
c1=n*(1-2*b-D)*n*sq; c2=n**2*sq
E=expand(L-Rr-c1*Cr-c2*Pa)
q,r=div(E, n*e-1, n)
print("rem",simplify(r))
print("c3 =",factor(q))
