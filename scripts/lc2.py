from sympy import *
n,b,D,e,sq,r1,r2,Pt=symbols('n beta Delta epsilon sq r1 r2 Pt')
m=b+D/2; d0=D/2-e
L=(n*(b+D)-1)*(n*b+1)*(sq*r1)-n*(b+D)*(n*b)*(sq*r2)
R=sq*(n*D-1)*Pt
hp=(m**2-d0**2)*r1-(m**2-(D/2)**2)*r2-e*(2*d0+e)*Pt
E=expand(L-R-n**2*sq*hp)
q,r=div(E,n*e-1,n); print(r); print(factor(q))
