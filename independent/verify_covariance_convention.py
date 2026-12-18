"""Is the covariance input `LocalDiamondFlow.cov` satisfiable with the Lean conventions?

Infinitesimal test: for the smear v(E,B) of `timeSmearedCurvature` and the
derivative d of the finite test action at s = 0, check pointwise in k that
    v(d Phi)(k) = i (k_R v(Phi))(k),   k_R = D^-1/2 Pi L_N Pi D^-1/2 .
k_R is symmetric, so this excludes a wrong sign, phase, weight or chirality.
Gaussian tests, random momenta; 50-digit arithmetic with differences in k."""
import sympy as sp, random
random.seed(4)
R=sp.Rational(13,10); w,k1,k2,k3=sp.symbols('w k1 k2 k3',real=True); K=sp.Matrix([k1,k2,k3]); I=sp.I
q=lambda:sp.Rational(random.randint(-9,9),10)
def herm():
    a=[[q() for _ in range(3)] for _ in range(3)]; return sp.Matrix(3,3,lambda i,j:a[min(i,j)][max(i,j)])
# real symmetric tests: sums of two Gaussians with constant tensors
def gauss():
    t0,x0=q(),[q() for _ in range(3)]; a,b=sp.Rational(random.randint(6,14),10),sp.Rational(random.randint(6,14),10)
    return sp.exp(-w**2/(4*a)+I*w*t0-(K.T*K)[0]/(4*b)-I*sum(K[i]*x0[i] for i in range(3)))
g=[gauss(),gauss()]; cE=[herm(),herm()]; cB=[herm(),herm()]
E=cE[0]*g[0]+cE[1]*g[1]; B=cB[0]*g[0]+cB[1]*g[1]
T=lambda F:F.applyfunc(lambda f:-I*sp.diff(f,w)); X=lambda i,F:F.applyfunc(lambda f:I*sp.diff(f,K[i]))
dt=lambda F:-I*w*F; dx=lambda i,F:I*K[i]*F
eps=sp.LeviCivita
def cross(F): # [x]x F, first index
    XF=[X(a,F) for a in range(3)]
    return sp.Matrix(3,3,lambda i,j:sum(eps(i,a,b)*XF[a][b,j] for a in range(3) for b in range(3)))
def scalar(F,wt):
    r=wt*T(F)/R
    D=dt(F); r-=(R**2*D-T(T(D))-sum((X(i,X(i,D)) for i in range(3)),sp.zeros(3)))/(2*R)
    return r+sum((T(X(i,dx(i,F))) for i in range(3)),sp.zeros(3))/R
def dPhi(E,B,wt=1,boost=1):
    # Phi = E - iB ; d Phi = scalar part - (A Phi + Phi A^T), A = i[x/R]x
    c=lambda F:(cross(F)+cross(F).T)/R*boost
    return scalar(E,wt)-c(B), scalar(B,wt)+c(E)
import mpmath as mp
mp.mp.dps=50
f_=lambda M:sp.lambdify((w,k1,k2,k3),M,'mpmath',cse=True)
def ang(x):
    kk=mp.sqrt(sum(c*c for c in x)); n=[c/kk for c in x]
    P=mp.matrix(3,3); C=mp.matrix(3,3)
    for i in range(3):
        for j in range(3):
            P[i,j]=(i==j)-n[i]*n[j]; C[i,j]=sum(int(eps(i,a,j))*n[a] for a in range(3))
    def Pi(S):
        A=P*S*P; return A-P*((A[0,0]+A[1,1]+A[2,2])/2)
    return kk,Pi,C
def smear(fE,fB,x,ph):
    kk,Pi,C=ang(x); return kk**mp.mpf('1.5')*(Pi(fE(ph*kk,*x))-C*Pi(fB(ph*kk,*x)))
def kR(v,x,h=mp.mpf('1e-12')):
    kk,Pi,_=ang(x); r2=mp.mpf(13)/10; r=mp.matrix(3,3)
    u=lambda y:v(y)/mp.sqrt(ang(y)[0])
    def sh(j,e): y=list(x); y[j]+=e; return y
    c=u(x); P=[(u(sh(j,h)),u(sh(j,-h))) for j in range(3)]
    lap=sum((p+m-2*c for p,m in P),mp.matrix(3,3))/h**2
    for i in range(3):   # k_i (R^2+Lap)(k_i u) = k_i^2 (R^2+Lap)u + 2 k_i d_i u
        r+=(x[i]**2*(r2**2*c+lap)+2*x[i]*(P[i][0]-P[i][1])/(2*h))/(2*r2)
    return Pi(r)/mp.sqrt(kk)
fE,fB=f_(E),f_(B); pts=[[mp.mpf(random.uniform(-1.5,1.5)) for _ in range(3)] for _ in range(8)]
def res(ph=1,**a):
    dE,dB=map(f_,dPhi(E,B,**a)); o=[]
    for x in pts:
        l=smear(dE,dB,x,ph); r=1j*kR(lambda y:smear(fE,fB,y,ph),x); o.append(mp.norm(l-r)/mp.norm(r))
    return o
show=lambda o:f'min {mp.nstr(min(o),3)}  max {mp.nstr(max(o),3)}'
ok=res(); assert max(ok)<1e-15
print('Lean conventions       ',show(ok))
for name,kw in [('boost sign reversed',dict(boost=-1)),('field weight 3 on test',dict(wt=-3)),('time phase reversed',dict(ph=-1))]:
    bad=res(**kw); assert min(bad)>1e-3; print(f'{name:23s}',show(bad))
