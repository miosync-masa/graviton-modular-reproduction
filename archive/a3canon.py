# 19k: 体積の対 (η̂, p_η) を使った正準変換で、装置の項を一定の電荷 q にできるか
import sympy as sp
eta,p,T,H,u,R=sp.symbols('eta p T H u R',real=True)
Om=R/(sp.cosh(u)+sp.cosh(eta)); Om0=Om.subs(eta,0); g=sp.simplify(Om/Om0)
s=sp.symbols('s'); G=sp.integrate(sp.simplify(g.subs(eta,s)),(s,0,eta))
def PB(A,B,pairs=[(eta,p),(T,H)]):
    return sp.simplify(sum(sp.diff(A,q)*sp.diff(B,pp)-sp.diff(A,pp)*sp.diff(B,q) for q,pp in pairs))
C=p+Om*H                       # 体積の対と装置（固有時 T、固有エネルギー H）
q=Om0*H; pn=p+q*(g-1); Tn=T/Om0-G+eta
print("{η̂,p'}=",PB(eta,pn)," {T',q}=",PB(Tn,q)," {T',p'}=",PB(Tn,pn)," {η̂,T'}=",PB(eta,Tn)," {p',q}=",PB(pn,q))
print("C − (p' + q) =",sp.simplify(C-(pn+q)))
print("dT/dη = {T,C} =",sp.simplify(PB(T,C))," ; dT'/dη = {T',C} =",sp.simplify(PB(Tn,C)))
print("N(x_i) と Ω_i(0) の一致：",sp.simplify((R**2-(R*sp.tanh(u/2))**2)/(2*R)-Om0))
print("G(η) =",sp.simplify(G))
