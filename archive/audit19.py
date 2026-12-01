import numpy as np, sys
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from edge import eta_rec, orbit
eps,vmax=0.1,0.9
# (1) 白音の閉形式 F(v;t,r) と brentq の比較：受信点 (t,r) までに届く方向の割合
def F(v,t,r):
    pp,pm=(1+t+r)/2,(1+t-r)/2
    return np.clip(pm/r*(pp/v-1),0,1) if r>0 else float(v<=(1+t)/2)
u,eta=1.3,0.4; t,r=orbit(eta,u); v=0.5
ths=np.linspace(0,np.pi,20001); arr=np.array([eta_rec(v,th,u)<=eta for th in ths])
print("F閉形式",F(v,t,r)," brentq",np.trapz(arr*np.sin(ths),ths)/2)
# (2) 割合 f(u,η_w) = ∫dv [F(η_w)-F(-η_w)]/(vmax-eps)
def f(u,ew):
    t1,r1=orbit(ew,u); t0,r0=orbit(-ew,u)
    return quad(lambda v:F(v,t1,r1)-F(v,t0,r0),eps,vmax,limit=200)[0]/(vmax-eps)
for ew in [0.5,1,2]:
    u=30; d=1-(np.cosh(u)+1)/(np.cosh(u)+np.cosh(ew)); print("u→∞ f/δ",ew,f(u,ew)/d)
for d in [1e-3,1e-4]:
    def neg(u):
        ce=(np.cosh(u)+1)/(1-d)-np.cosh(u); return -f(u,np.arccosh(ce))/np.sqrt(d)
    res=minimize_scalar(neg,bounds=(1e-6,4),method='bounded'); print("δ",d,"max f/√δ",-res.fun,"at u",res.x, " center",-neg(1e-6))
# (3) sin 型プロファイルの標準偏差
print("sin std",np.sqrt(1/12-1/(2*np.pi**2)), " 比 31.50→",31.50*np.sqrt(1/12-1/(2*np.pi**2))/0.5)
