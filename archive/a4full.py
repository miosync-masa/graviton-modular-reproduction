# 19j: 一般の TT データ（h≠0, P≠0）で、電気・磁気の両方の Weyl について
#   共形モジュラー流 L_ξ C  と  縮約 ADM 流 + 体積項（K→K + cγ, c=-1/R）を比べる
import sympy as sp, numpy as np
t,x,y,z=sp.symbols('t x y z',real=True); R=sp.Integer(1); X=[t,x,y,z]; S=[x,y,z]
def TT(k):
    k=sp.Matrix(k); kn=k/sp.sqrt(k.dot(k))
    a=sp.Matrix([1,0,0]) if abs(float(kn[0]))<0.9 else sp.Matrix([0,1,0])
    e1=(a-a.dot(kn)*kn); e1=e1/sp.sqrt(e1.dot(e1)); e2=kn.cross(e1)
    return e1*e1.T-e2*e2.T, e1*e2.T+e2*e1.T
waves=[((1,2,0),1.0,0.0,0.3),((0,1,3),0.7,0.4,1.1),((2,-1,1),0.0,1.3,2.0),((-1,1,1),0.5,-0.6,0.7)]
h=sp.zeros(3,3)
for k,ap,ax,ph0 in waves:
    ep,ex=TT(k); kk=sp.Matrix(k); w=sp.sqrt(kk.dot(kk))
    h+=(ap*ep+ax*ex)*0.3*sp.cos(w*t-kk.dot(sp.Matrix(S))+ph0)   # 進行波：t=0 で h も P も非ゼロ
H4=sp.zeros(4,4)
for i in range(3):
    for j in range(3): H4[i+1,j+1]=h[i,j]
D=sp.diff
def Riem(a,b,c,d): return sp.Rational(1,2)*(D(H4[a,d],X[b],X[c])+D(H4[b,c],X[a],X[d])-D(H4[b,d],X[a],X[c])-D(H4[a,c],X[b],X[d]))
xi=[(R**2-t**2-x**2-y**2-z**2)/(2*R)]+[-t*s/R for s in S]
pt={t:0,x:0.23,y:-0.31,z:0.12}
ev=lambda e: float(sp.N(e.subs(pt)))
def Lie(a,b,c,d):
    v=sum(xi[e]*D(Riem(a,b,c,d),X[e]) for e in range(4)); L=[a,b,c,d]
    for p in range(4):
        for e in range(4):
            n=L.copy(); n[p]=e; v+=Riem(*n)*D(xi[e],X[L[p]])
    return v
LE=np.array([[ev(Lie(0,i,0,j)) for j in range(1,4)] for i in range(1,4)])
LB=np.array([[[ev(Lie(0,i,j,k)) for k in range(1,4)] for j in range(1,4)] for i in range(1,4)])
# ---- ADM 側（t=0 の値で、空間のみ）
h0=h.subs(t,0); P0=(D(h,t)/2).subs(t,0); N=xi[0].subs(t,0); c=-1/R
def Gam(hh,k,i,j): return sp.Rational(1,2)*(D(hh[k,i],S[j])+D(hh[k,j],S[i])-D(hh[i,j],S[k]))  # 下付き Γ_kij
def Ric(hh,i,j):
    tr=sum(hh[k,k] for k in range(3))
    return sp.Rational(1,2)*(-sum(D(hh[i,j],s,2) for s in S)-D(tr,S[i],S[j])+sum(D(hh[j,k],S[k],S[i])+D(hh[i,k],S[k],S[j]) for k in range(3)))
dh=sp.Matrix(3,3,lambda i,j:2*N*P0[i,j])
dP=sp.Matrix(3,3,lambda i,j:-sum(Gam(h0,k,i,j)*D(N,S[k]) for k in range(3))-N*Ric(h0,i,j))
# 校正：N=1 のとき ADM 流が ∂_t に一致するか
Ecal=np.array([[ev(Ric(sp.Matrix(3,3,lambda a,b:2*P0[a,b]),i,j)) for j in range(3)] for i in range(3)])
E4t=np.array([[ev(D(Riem(0,i,0,j),t)) for j in range(1,4)] for i in range(1,4)])
print("校正 |∂_tE(4D) − ADM(N=1)| =",np.abs(E4t-Ecal).max())
red_E=np.array([[ev(Ric(dh,i,j)) for j in range(3)] for i in range(3)])
P0n=np.array([[ev(P0[i,j]) for j in range(3)] for i in range(3)])
full_E=red_E+c*P0n
# 磁気型 B_ijk = R_{0ijk} = ∂_k K_ij − ∂_j K_ik + Γ 項（背景 K=0 なので縮約では Γ(h)·K_bg のみ）
def Bred(i,j,k): return D(dP[i,j],S[k])-D(dP[i,k],S[j])
red_B=np.array([[[ev(Bred(i,j,k)) for k in range(3)] for j in range(3)] for i in range(3)])
# 体積項の候補 A：K→K+cγ（γ=δ+h）。D_k(cγ)=0 なので B は変わらない
fullA_B=red_B
# 候補 B：K_bg=cδ（平坦の δ）。D_k(cδ_ij) = -c(Γ_jki+Γ_ikj) が残る
def corrB(i,j,k):
    dk=-c*(Gam(h0,j,k,i)+Gam(h0,i,k,j)); dj=-c*(Gam(h0,k,j,i)+Gam(h0,i,j,k)); return dk-dj
fullB_B=red_B+np.array([[[ev(corrB(i,j,k)) for k in range(3)] for j in range(3)] for i in range(3)])
# 符号校正：N=1 で R_{0ijk} の ∂_t と ADM の ∂_t B
Bcal=np.array([[[ev(D(-sum(0 for _ in [0])-Ric(h0,i,j),S[k])-D(-Ric(h0,i,k),S[j])) for k in range(3)] for j in range(3)] for i in range(3)])
B4t=np.array([[[ev(D(Riem(0,i,j,k),t)) for k in range(1,4)] for j in range(1,4)] for i in range(1,4)])
print("校正 |∂_tB(4D) − ADM(N=1)| =",np.abs(B4t-Bcal).max())
print("E: |L_ξE − 縮約| =",np.abs(LE-red_E).max(),"  |L_ξE − (縮約+体積項)| =",np.abs(LE-full_E).max())
print("B: |L_ξB − 縮約| =",np.abs(LB-red_B).max(),"  候補A(K+cγ) =",np.abs(LB-fullA_B).max(),"  候補B(K+cδ) =",np.abs(LB-fullB_B).max(),"  max|L_ξB| =",np.abs(LB).max())
