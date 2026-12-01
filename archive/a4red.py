# 19h: 共形モジュラー流（L_ξ C）と ADM の縮約流・完全な変換を、一般の点で比べる
import sympy as sp, numpy as np
t,x,y,z=sp.symbols('t x y z',real=True); R=sp.Integer(1); X=[t,x,y,z]; S=[x,y,z]
def TT(k):
    k=sp.Matrix(k); kn=k/sp.sqrt(k.dot(k))
    a=sp.Matrix([1,0,0]) if abs(float(kn[0]))<0.9 else sp.Matrix([0,1,0])
    e1=(a-a.dot(kn)*kn); e1=e1/sp.sqrt(e1.dot(e1)); e2=kn.cross(e1)
    return e1*e1.T-e2*e2.T, e1*e2.T+e2*e1.T
waves=[((1,2,0),1.0,0.0),((0,1,3),0.7,0.4),((2,-1,1),0.0,1.3)]
h=sp.zeros(3,3)
for k,ap,ax in waves:
    ep,ex=TT(k); kk=sp.Matrix(k); w=sp.sqrt(kk.dot(kk)); ph=kk.dot(sp.Matrix(S))
    h+= (ap*ep+ax*ex)*2*sp.sin(w*t)*sp.cos(ph)      # 定在波：t=0 で h=0
H4=sp.zeros(4,4)
for i in range(3):
    for j in range(3): H4[i+1,j+1]=h[i,j]
def Riem(a,b,c,d):
    D=sp.diff
    return sp.Rational(1,2)*(D(H4[a,d],X[b],X[c])+D(H4[b,c],X[a],X[d])-D(H4[b,d],X[a],X[c])-D(H4[a,c],X[b],X[d]))
xi=[(R**2-t**2-x**2-y**2-z**2)/(2*R)]+[-t*s/R for s in S]
pt={t:0,x:0.31,y:-0.22,z:0.17}
def ev(e): return float(sp.N(e.subs(pt)))
Rm={}
idx=[(0,i,0,j) for i in range(1,4) for j in range(1,4)]
def LieE(i,j):
    a,b,c,d=0,i,0,j
    val=sum(xi[e]*sp.diff(Riem(a,b,c,d),X[e]) for e in range(4))
    for pos in range(4):
        abcd=[a,b,c,d]
        for e in range(4):
            new=abcd.copy(); new[pos]=e
            val+=Riem(*new)*sp.diff(xi[e],X[abcd[pos]])
    return val
LE=np.array([[ev(LieE(i,j)) for j in range(1,4)] for i in range(1,4)])
# ADM：t=0 で h=0、P=½∂_t h。縮約流 δh=2NP -> δE=δR3(2NP)、完全な変換は + 交差項 -P/R
N=xi[0].subs(t,0); P=(sp.diff(h,t)/2).subs(t,0); hh=2*N*P
def dR3(i,j):
    D=sp.diff; trh=sum(hh[k,k] for k in range(3))
    return sp.Rational(1,2)*(-sum(D(hh[i,j],s,2) for s in S)-D(trh,S[i],S[j])+sum(D(hh[j,k],S[k],S[i])+D(hh[i,k],S[k],S[j]) for k in range(3)))
red=np.array([[ev(dR3(i,j)) for j in range(3)] for i in range(3)])
Pn=np.array([[ev(P[i,j]) for j in range(3)] for i in range(3)])
full=red-Pn/float(R)
print("L_ξE（共形モジュラー流）:\n",LE.round(6)); print("縮約流 δR3(2NP):\n",red.round(6)); print("完全な変換 = 縮約 − P/R:\n",full.round(6))
print("|L_ξE−縮約| =",np.abs(LE-red).max(),"  |L_ξE−完全| =",np.abs(LE-full).max())
