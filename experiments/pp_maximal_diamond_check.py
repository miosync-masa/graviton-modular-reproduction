import numpy as np
from numpy.polynomial import Polynomial as Pol
from numpy.polynomial.legendre import leggauss

u=Pol([0,1])
y0=1-u*u
a=u+1
k=32
grid,weights=leggauss(k)

def integrated_from_vertex(p,tip,subtract):
    shifted=p(Pol([tip,1]))
    answer=Pol(np.r_[0, shifted.coef / np.arange(1,len(shifted.coef)+1)])
    assert np.allclose(answer.coef[:subtract],0)
    return Pol(answer.coef[subtract:] if len(answer.coef)>subtract else [0.])(u-tip)

def jacobi(profile,tip):
    d=u-tip
    l1=integrated_from_vertex(d*d*profile,tip,2)
    l2=-integrated_from_vertex(d*d*l1*l1,tip,2)
    return l1,l2

def add(poly,j,k,c):
    if min(j,k)>=0 and c: poly[j,k]=poly.get((j,k),0.)+c

def lap(poly):
    result={}
    for (j,k),c in poly.items():
        add(result,j-2,k,j*(j-1)*c)
        add(result,j,k-1,4*k*(k+2)*c)
    return result

def correction_basis(j,k):
    return {(j,k):1.,(j+2,k):-1.,(j,k+1):-1.}

def maximal_polynomial(profile,b):
    base={(j,0):c for j,c in enumerate(b.coef)}
    rhs=profile.deriv()*.5-b.deriv(2)
    deg=max(len(rhs.coef)-1,0)
    powers=[(j,k) for j in range(deg+1) for k in range((deg-j)//2+1)]
    mat=np.array([[lap(correction_basis(*p)).get(q,0.) for p in powers] for q in powers])
    coef=np.linalg.solve(mat,np.array([rhs.coef[j] if k==0 else 0 for j,k in powers]))
    for p,c in zip(powers,coef):
        for q,v in correction_basis(*p).items():
            add(base,*q,c*v)
    return base

def int1(poly):
    return np.dot(weights,poly(grid))

def factorial_output(profile):
    lm,lm2=jacobi(profile,-1)
    lp,lp2=jacobi(profile,1)
    d1=lm-lp
    d2=lm2-lp2
    y1=-y0*y0*d1/2
    y2=y0**3*d1*d1/8-y0*y0*d2/2
    b=(lm-(1-u)/2*d1)/2
    edge1=y0*b
    edge2=( (1-u)*(y0*y0*d1*d1/8-y0*d2/2)+y1*lm/2+y0*lm2)/2
    a2=2*np.pi*int1((1-u)*(y0*y0*d1*d1/8-y0*d2/2)+y0*lm2)
    volume_boundary=2*np.pi*int1(y2/2+profile*y0*y1/8+edge2*y0.deriv()/2+edge1*y1.deriv()/4)
    t=maximal_polynomial(profile,b)
    z=grid[:,None]
    s=(1-z*z)*(grid[None,:]+1)/2
    integration_weights=weights[:,None]*weights[None,:]*(1-z*z)/2
    T=sum(c*z**j*s**k for (j,k),c in t.items())
    Tu=sum(c*j*z**(j-1)*s**k for (j,k),c in t.items() if j)
    Ts=sum(c*k*z**j*s**(k-1) for (j,k),c in t.items() if k)
    # t_graph=(x^2-y^2)T; integrate over transverse angle analytically.
    energy= -np.pi/4*np.sum(integration_weights*(
      (2*np.sqrt(s)*T+2*s**1.5*Ts)**2+4*s*T*T+s*s*(Tu-profile(z)/2)**2))
    v2=volume_boundary+energy
    mode_a=grid[:,None]+1
    lam=(grid[None,:]+1)/2
    quad=weights[:,None]*weights[None,:]/2
    # Integrate Phi'' using the polynomial profile along the background generator.
    shift=profile(u-1)
    phi=sum(c*mode_a**(j+2)*lam**(j+3)/((j+2)*(j+3)) for j,c in enumerate(shift.coef))
    phip=sum(c*mode_a**(j+2)*lam**(j+2)/(j+2) for j,c in enumerate(shift.coef))
    qrad=4*np.pi*np.sum(quad*(lam*(1-lam)*phip**2-2*phi**2))
    fixed_area=-4*np.pi*np.sum(quad*lam*(1-lam)*((phip-phi/lam)/lam)**2)
    I=sum(c*mode_a**(j+2)/((j+2)*(j+3)*(j+4)) for j,c in enumerate(shift.coef))
    phi_R=sum(c*mode_a**(j+2)/((j+2)*(j+3)) for j,c in enumerate(shift.coef))
    pairing_corner=4*np.pi*np.sum(weights[:,None]*phi_R*I)
    a_dir=grid+1
    u_rim=a_dir-1
    J1=integrated_from_vertex(lm,-1,0)
    J2=integrated_from_vertex(lm2,-1,0)
    H1=(y0*d1/2+2*J1)
    H2=y0*(d2+2*J1*d1)/2+2*J2+2*J1*J1
    E1=(2-a_dir)*H1(u_rim)/2
    E1p=(2-a_dir)*(H1(u_rim)+a_dir*H1.deriv()(u_rim))/2
    E2=(2-a_dir)*H2(u_rim)/2
    shift_area=2*np.pi*np.dot(weights,E1**2/2+E1*E1p-2*E2)
    assert abs(shift_area-(a2-fixed_area)) < 1.e-10
    return a2,v2,-a2+2*v2,qrad,fixed_area,shift_area,pairing_corner

for desc,profile in [('1',Pol([1])),('u',u),('1+u',1+u),('u^2',u*u),('0',Pol([0]))]:
    values=factorial_output(profile)
    print(desc,' '.join(f'{v: .10f}' for v in values))
