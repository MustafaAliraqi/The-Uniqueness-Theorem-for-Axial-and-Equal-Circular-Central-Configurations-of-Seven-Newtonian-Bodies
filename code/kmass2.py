from flint import arb, arb_mat
from krawczyk import krawczyk, center, sc, N

def Amat(X):
    A=arb_mat(7,7)
    for i in range(6):
        for j in range(7):
            if i==j: A[i,j]=arb(0); continue
            a,b=(i,j) if i<j else (j,i)
            s,c=sc(X[b]-X[a]); sg=1 if j>i else -1
            A[i,j]=sg*c/(4*s*s)
    for j in range(7): A[6,j]=arb(1)
    return A

def mass_dev(r_theta):
    """rigorous bound r_m with |m_i-1/7|<=r_m for every m>=0 with B(theta)m=0 (rows 1..6), sum m=1, theta in box"""
    th,_=center()
    c=[arb(0)]+[arb(th[k].mid()) for k in range(1,N)]
    X=[arb(0)]+[arb(th[k].mid(), r_theta) for k in range(1,N)]
    Ac=Amat(c); AX=Amat(X)
    Am=arb_mat(7,7,[arb(Ac[i,j].mid()) for i in range(7) for j in range(7)])
    C=Am.inv(); C=arb_mat(7,7,[arb(C[i,j].mid()) for i in range(7) for j in range(7)])
    e7=arb_mat(7,1,[arb(0)]*6+[arb(1)])
    m0=C*e7
    I=arb_mat(7,7)
    for i in range(7): I[i,i]=arb(1)
    M=I-C*AX
    q=max(float(sum((abs(M[i,j]).upper() for j in range(7)),arb(0)).upper()) for i in range(7))
    if q>=1: return None
    Mm0=M*m0
    t=max(float(abs(Mm0[i,0]).upper()) for i in range(7))     # ||(I-CA)m0||_inf
    dm=t/(1-q)                                                   # ||m-m0||_inf <= dm
    off=max(abs(float((m0[i,0]-arb(1)/7).upper())) for i in range(7))
    return dm+off+1e-15

if __name__=="__main__":
    for r in [3e-4,5e-4,7e-4,9e-4,1.1e-3,1.4e-3,1.8e-3]:
        rm=mass_dev(r)
        if rm is None: print(r,"q>=1"); continue
        ok,w=krawczyk(r,rm)
        print("r_theta=%g  r_m=%.5f (%.2f r_theta)  Krawczyk: %s (worst %.3f)"%(r,rm,rm/r,"PASS" if ok else "fail",w))
