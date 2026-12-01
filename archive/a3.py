# 19c: 平坦ダイアモンドの共形キリング場に沿う装置の時計の刻み
import numpy as np
R=1.0
def tr(eta,u): D=np.cosh(u)+np.cosh(eta); return R*np.sinh(eta)/D, R*np.sinh(u)/D
# ∂_η (t,r) と 平坦の CKV ((R²-t²-r²)/2R, -tr/R) の一致、|∂_η| と Ω の一致
for eta,u in [(0.3,0.5),(-1.2,0.1),(2.0,1.5)]:
    h=1e-6; t1,r1=tr(eta+h,u); t0,r0=tr(eta-h,u); dt,dr=(t1-t0)/2/h,(r1-r0)/2/h
    t,r=tr(eta,u); print("CKV check",dt-(R*R-t*t-r*r)/(2*R), dr-(-t*r/R), " |xi|-Omega", np.sqrt(dt*dt-dr*dr)-R/(np.cosh(u)+np.cosh(eta)))
# 中心の装置 u=0 が読む時刻：殻 r=vR の過去光円錐上の信号は t=R(2v-1) に中心へ届く -> η=2 artanh(2v-1)
eps=0.1
for vmax in [0.5,0.8,0.9,0.95]:
    e0,e1=2*np.arctanh(2*eps-1),2*np.arctanh(2*vmax-1)
    rate=lambda e,u: (1+np.cosh(u))/(np.cosh(u)+np.cosh(e))   # |ξ(η)|/|ξ(0)|
    es=np.linspace(e0,e1,2001)
    print(f"vmax={vmax}: η∈[{e0:.2f},{e1:.2f}]  中心の刻みの比 min={rate(es,0).min():.3f}")
# 端に寄せた装置（u 大）：同じ η 区間での刻みの変動
e0,e1=2*np.arctanh(2*eps-1),2*np.arctanh(2*0.9-1)
for u in [1,2,4,6,8]:
    es=np.linspace(e0,e1,2001); rr=(np.cosh(u)+1)/(np.cosh(u)+np.cosh(es))
    print(f"u={u}: r/R={np.tanh(u/2):.4f}  刻みの変動 1-min={1-rr.min():.2e}  (評価 cosh(η)/cosh(u) ~ {np.cosh(max(abs(e0),abs(e1)))/np.cosh(u):.2e})")
