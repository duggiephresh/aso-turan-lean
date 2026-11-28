# Prototype of the Lean kernel checker: fixed-point integer interval arithmetic for Psi, plus branch-and-bound.
import sys, time
P=int(sys.argv[1]) if len(sys.argv)>1 and __name__=="__main__" else 40
EK=int(sys.argv[2]) if len(sys.argv)>2 else 4   # eps <= 2^-EK
ONE=1<<P
def fdiv(a,b): return a//b
def cdiv(a,b): return -((-a)//b)
def isqrt(n):
    import math; return math.isqrt(n)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[1],a[1]-b[0])
def mul(a,b):
    ps=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
    return (min(ps)>>P, cdiv(max(ps),ONE))
def div(a,b):
    if b[0]<=0: return None
    qs=[(x<<P, y) for x in a for y in b]
    return (min(fdiv(x,y) for x,y in qs), max(cdiv(x,y) for x,y in qs))
def sqrt(a):
    if a[0]<0: return None
    lo=isqrt(a[0]<<P); h=isqrt(a[1]<<P)
    if h*h<(a[1]<<P): h+=1
    return (lo,h)
def c(x): return (x,x)
def sq(a):
    if a[0]>=0: return mul(a,a)
    if a[1]<=0: return mul(a,a)
    m=max(-a[0],a[1]); return (0,cdiv(m*m,ONE))
class Fail(Exception): pass
def chk(x):
    if x is None: raise Fail
    return x
def psi(be,De,ta,ep):
    one=c(ONE)
    al=add(be,De); de=sub(De,ep); Y=sub(one,ta); e=sub(Y,add(ep,ep)); K=add(sq(e),sq(Y))
    def U(X): return add(X,e)
    def s(X): return chk(sqrt(chk(div(add(sq(X),sq(Y)),U(X)))))
    def hd(X1,X2): return sub(one,chk(div(K,mul(U(X1),U(X2)))))
    P1=sub(sub(one,be),ep); P2=sub(one,be); Q1=sub(one,al); Q2=add(Q1,ep)
    sP1,sP2,sQ1,sQ2=s(P1),s(P2),s(Q1),s(Q2)
    sP=add(sP1,sP2); sQ=add(sQ1,sQ2)
    sdPQ1=chk(div(hd(P1,Q1),add(sP1,sQ1)))
    sdPQ2=chk(div(hd(P2,Q2),add(sP2,sQ2)))
    hdQ=hd(Q1,Q2)
    sdQ=chk(div(hdQ,sQ))
    UP1,UP2,UQ1,UQ2=U(P1),U(P2),U(Q1),U(Q2)
    hdd=chk(div(mul(K,add(add(UQ1,UQ2),de)),mul(mul(UP1,UP2),mul(UQ1,UQ2))))
    inner=sub(chk(div(hdd,sP)), chk(div(mul(hdQ,add(sdPQ1,sdPQ2)),mul(sP,sQ))))
    C2=sub(add(sdPQ1,sdQ),mul(be,inner))
    m=add(be,(De[0]>>1, cdiv(De[1],2)))
    cc=sq(sub(one,m)); A=chk(div(one,sub(sub(one,m),ep)))
    d0=sub((De[0]>>1, cdiv(De[1],2)),ep); 
    if d0[0]<0: d0=(0,d0[1])   # d0 >= 0 on the domain (Delta >= 2 eps)
    W1=sq(d0); W2=sq((De[0]>>1, cdiv(De[1],2)))
    r1=chk(sqrt(mul(A,add(cc,W1)))); r2=chk(sqrt(mul(A,add(cc,W2))))
    P2t=sub(r1,chk(div(mul(sub(sq(m),W2),A),add(r1,r2))))
    Rn=sub(sub(one,add(be,be)),De)
    Rn=(max(Rn[0],ta[0]),max(Rn[1],ta[0]))
    return add(mul(Rn,C2),P2t)
def tighten(B):
    b0,b1,D0,D1,t0,t1,e0,e1=B
    D0=max(D0,2*e0); t0=max(t0,e0)
    t1=min(t1,ONE-2*b0-D0); D1=min(D1,ONE-2*b0-t0); b1=min(b1,(ONE-D0-t0)//2)
    if t0>t1 or D0>D1 or b0>b1 or e0>e1: return None
    return (b0,b1,D0,D1,t0,t1,e0,e1)
def ok(B):
    T=tighten(B)
    if T is None: return True
    b0,b1,D0,D1,t0,t1,e0,e1=T
    try: v=psi((b0,b1),(D0,D1),(t0,t1),(e0,e1))
    except Fail: return False
    return v[0]>0
def split(B):
    w=[B[1]-B[0],B[3]-B[2],B[5]-B[4],(B[7]-B[6])*WE]
    j=max(range(4),key=lambda i:w[i]); m=(B[2*j]+B[2*j+1])//2
    L=list(B); R=list(B); L[2*j+1]=m; R[2*j]=m
    return tuple(L),tuple(R)
WE=float(sys.argv[3]) if len(sys.argv)>3 else 4
def main():
    root=(0,ONE//2,0,ONE,0,ONE,0,ONE>>EK)
    stack=[root]; leaves=0; evals=0; maxd=0
    t=time.time()
    stack=[(root,0)]
    while stack:
        B,d=stack.pop(); evals+=1
        if ok(B): leaves+=1; maxd=max(maxd,d); continue
        if d>60: print("FAIL deep",B); return
        L,R=split(B); stack.append((L,d+1)); stack.append((R,d+1))
    print(f"P={P} EK={EK} leaves={leaves} evals={evals} maxdepth={maxd} time={time.time()-t:.1f}s")
if __name__=="__main__": main()
