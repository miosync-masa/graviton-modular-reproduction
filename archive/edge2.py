import numpy as np
from edge import eta_rec, eps, vmax
def frac(u,etaw,nv=80,nth=240):
    vs=np.linspace(eps,vmax,nv)
    ths=np.concatenate([np.geomspace(1e-6,1e-1,80),np.linspace(0.1,np.pi,nth)])
    w=np.gradient(-np.cos(ths)); acc=tot=0
    for v in vs:
        for th,wt in zip(ths,w):
            tot+=wt
            if abs(eta_rec(v,th,max(u,1e-9)))<=etaw: acc+=wt
    return acc/tot
for d in [1e-2,1e-3,1e-4]:
    row=[]
    for u in [0,0.5,1,2,4]:
        ce=(np.cosh(u)+1)/(1-d)-np.cosh(u); etaw=np.arccosh(ce)
        row.append((u,etaw,frac(u,etaw)))
    best=max(row,key=lambda x:x[2])
    print(f"δ={d:.0e}: "+"  ".join(f"u={u}:η_w={e:.3f},f={f:.3e}" for u,e,f in row)+f"  | best f/√δ={best[2]/np.sqrt(d):.3f}")
