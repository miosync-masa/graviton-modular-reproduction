# 19g 検算：中心近くで P_ij 一定（TT）、h_ij = s·2N P_ij、δK_bg = -s ∂i∂jN の符号規約を両方試す
import sympy as sp
x,y,z,R=sp.symbols('x y z R',positive=True); X=[x,y,z]
N=(R**2-x**2-y**2-z**2)/(2*R)
P=sp.diag(1,-1,0)
for s in [1,-1]:
    h=[[s*2*N*P[i,j] for j in range(3)] for i in range(3)]
    tr=sum(h[i][i] for i in range(3))
    def dR(i,j):  # 線形化 Ricci（平坦背景）
        lap=sum(sp.diff(h[i][j],X[k],2) for k in range(3))
        return sp.Rational(1,2)*(-lap-sp.diff(tr,X[i],X[j])+sum(sp.diff(h[j][k],X[k],X[i])+sp.diff(h[i][k],X[k],X[j]) for k in range(3)))
    Ric=sp.Matrix(3,3,lambda i,j: sp.simplify(dR(i,j)))
    Kb=sp.Matrix(3,3,lambda i,j: s*sp.diff(N,X[i],X[j]))   # ∂_tγ=2sNK と ∂_tK=s·DDN+…（K の符号規約を反転すると両方反転）
    trK=Kb.trace()
    cross=trK*P+P.trace()*Kb-(Kb*P+P*Kb)
    at0={x:0,y:0,z:0}
    print("s=",s," 二次項(Ricci):",[sp.simplify(Ric[i,i].subs(at0)) for i in range(3)],
          " 交差項:",[sp.simplify(cross[i,i]) for i in range(3)],
          " 和:",[sp.simplify(Ric[i,i].subs(at0)+cross[i,i]) for i in range(3)])
