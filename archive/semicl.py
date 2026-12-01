# 19a: 記録を保つ装置は半古典か（スケーリング模型）
# ダイアモンド半径 R、t=0 のブースト電荷 K = (pi/(hbar c R)) ∫ (R^2-r^2) T00 d^3x （無次元）
# 記録 N 個を r0=R/2 の殻に、幅 w=R/sqrt(N) の波束で置く（12c の共有殻）。各窓の平均量子数 nbar。
import numpy as np
k1=lambda N: (np.pi*0.75)*np.sqrt(N)        # 1 量子あたりの K（omega=c/w）
def table(a,theta=0.5,nbar=1.0):
    # 重力予算：E <= R c^4/(2G)  ->  K_budget = (pi*0.75)*a/2,  a=R^2/lP^2
    Kb=np.pi*0.75*a/2
    Nmax=(theta*Kb/(np.pi*0.75*nbar))**(2/3)   # 記録に予算の theta を使う
    N=Nmax
    Krec=N*nbar*k1(N); dKf=np.sqrt(N*nbar)*k1(N)
    Kclock=(1-theta)*Kb; sig_max=Kclock/2      # 台が [0,Kclock] なら標準偏差 <= Kclock/2
    return N,Krec,dKf,sig_max,sig_max/dKf
for a in [1e6,1e10,1e20,1e40,1e70]:
    N,Krec,dKf,s,m=table(a)
    print(f"a={a:.0e}  N={N:.2e}  N/a^(2/3)={N/a**(2/3):.3f}  dK_field={dKf:.2e}  sigma_clock<= {s:.2e}  margin={m:.2e}  a^(1/3)={a**(1/3):.2e}")
# 時刻分解能：clock の sigma_p ~ 1/sigma_K、窓のブースト時間 ~ w/R = N^-1/2
