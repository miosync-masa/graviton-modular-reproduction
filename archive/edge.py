# 19d: 端の装置（共形座標 u、方向 z）が過去光円錐上の記録を受信する η
import numpy as np
from scipy.optimize import brentq
R=1.0; eps=0.1; vmax=0.9
def orbit(eta,u):
    D=np.cosh(u)+np.cosh(eta); return R*np.sinh(eta)/D, R*np.sinh(u)/D
def eta_rec(v,th,u):
    t0=-R+v*R; xp=np.array([v*R*np.sin(th),0,v*R*np.cos(th)])
    def g(e):
        t,r=orbit(e,u); return (t-t0)-np.linalg.norm(np.array([0,0,r])-xp)
    lo,hi=-60,60
    return brentq(g,lo,hi,xtol=1e-12)
def stats(u,etaw,nv=60,nth=400):
    vs=np.linspace(eps,vmax,nv); 
    # 角度は cosθ で一様（立体角）。小さい角を解像するため θ を対数格子でも補う
    ths=np.concatenate([np.geomspace(1e-6,1e-1,200),np.linspace(0.1,np.pi,nth)])
    w_th=np.gradient(-np.cos(ths)); acc=0; tot=0
    for v in vs:
        for th,wt in zip(ths,w_th):
            e=eta_rec(v,th,u); tot+=wt
            if abs(e)<=etaw: acc+=wt
    frac=acc/tot
    delta=1-(np.cosh(u)+1)/(np.cosh(u)+np.cosh(etaw))
    return frac,delta
if __name__=="__main__":
    # 中心（u=0）の受信区間の確認
    print("u=0 center check  v=0.5 θ arbitrary:",[round(eta_rec(0.5,th,1e-9),4) for th in [0.1,1,3]], " 予想 2artanh(0)=0")
    for u in [2,4,6,8]:
        for etaw in [0.5,1.0,2.0]:
            f,d=stats(u,etaw)
            print(f"u={u} r/R={np.tanh(u/2):.4f} η_w={etaw}: 読める割合 f={f:.3e}  刻みのずれ δ={d:.3e}  f/δ={f/d:.3f}")
