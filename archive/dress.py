# 19b 検算：正エネルギー時計の共変 POVM による相対化 = Θ(q) で挟んだ JSS のドレス（時間平滑版）
import numpy as np
rng=np.random.default_rng(1)
E=np.array([0,1,3,4]); d=len(E)            # 場（の模型）のブースト固有値（整数）
a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
Q=40; qs=np.arange(0,Q)                     # 時計エネルギー q>=0（整数格子、t は周期 2π）
sig=2.5; phi=lambda w: np.exp(-w**2/(2*sig**2))   # 定常な共変 POVM の核 E0(q,q')=phi(q-q')（正定値）
# (A) 相対化 R_E(a)=∫dt/2π e^{-iqt}E0 e^{iqt} ⊗ e^{iHt} a e^{-iHt}，t を数値積分
nt=512; ts=2*np.pi*np.arange(nt)/nt
E0=phi(qs[:,None]-qs[None,:])
R=np.zeros((Q*d,Q*d),complex)
for t in ts:
    U=np.exp(-1j*qs*t); C=(U[:,None]*E0*U.conj()[None,:])
    At=(np.exp(1j*E*t)[:,None]*a*np.exp(-1j*E*t)[None,:])
    R+=np.kron(C,At)/nt
# (B) Θ(q) e^{iHp} a_phi e^{-iHp} Θ(q)：|q>|j> -> Σ_i a_ij phi(E_i-E_j) |q-E_j+E_i>|i>（半直線の外は捨てる）
aphi=a*phi(E[:,None]-E[None,:])
D=np.zeros_like(R)
for q in qs:
    for j in range(d):
        for i in range(d):
            qn=q-E[j]+E[i]
            if 0<=qn<Q: D[qn*d+i,q*d+j]+=aphi[i,j]
print("max|R-D| =",np.abs(R-D).max(), " max|D| =",np.abs(D).max())
# 不変性：[q⊗1+1⊗H, R]=0
K=np.kron(np.diag(qs),np.eye(d))+np.kron(np.eye(Q),np.diag(E))
print("max|[K,R]| =",np.abs(K@R-R@K).max())
K2=np.kron(np.diag(qs),np.eye(d))-np.kron(np.eye(Q),np.diag(E))
print("max|[q-H,R]| =",np.abs(K2@R-R@K2).max())
# 生成：phi(ΔE) が零にならないので a_phi から a を復元できる
print("min phi(ΔE) =",phi(E[:,None]-E[None,:]).min())
