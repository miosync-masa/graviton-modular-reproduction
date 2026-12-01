from fractions import Fraction as F
from itertools import product

class P(dict):
    def __add__(a,b):
        if not isinstance(b,P): b=P({(0,0,0):b})
        c=P(a)
        for k,v in b.items():
            c[k]=c.get(k,0)+v
            if not c[k]: del c[k]
        return c
    __radd__=__add__
    def __neg__(a): return P({k:-v for k,v in a.items()})
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if not isinstance(b,P): return P({k:v*b for k,v in a.items() if v*b})
        c=P()
        for i,v in a.items():
            for j,w in b.items():
                k=tuple(x+y for x,y in zip(i,j))
                c[k]=c.get(k,0)+v*w
        return P({k:v for k,v in c.items() if v})
    __rmul__=__mul__
    def d(a,i):
        return P({tuple(k[j]-(j==i) for j in range(3)):k[i]*v for k,v in a.items() if k[i]})
    def lap(a): return sum(a.d(i).d(i) for i in range(3))
    def degree(a): return max((sum(k) for k in a),default=-1)

u,x,y=[P({tuple(int(j==i) for j in range(3)):1}) for i in range(3)]
s=x*x+y*y
r2=u*u+s
rho=1-r2
q=x*x-y*y
q0=F(1,3)*u*q

def solve(boundary,rhs):
    forcing=rhs-boundary.lap()
    n=forcing.degree()
    if n<0:return boundary
    keys=sorted((a,b,c) for a,b,c in product(range(n+1),repeat=3) if a+b+c<=n)
    columns=[(rho*P({k:1})).lap() for k in keys]
    M=[[F(col.get(k,0)) for col in columns]+[F(forcing.get(k,0))] for k in keys]
    m=len(keys)
    for i in range(m):
        j=next(j for j in range(i,m) if M[j][i])
        M[i],M[j]=M[j],M[i]
        t=M[i][i]
        M[i]=[v/t for v in M[i]]
        for j in range(m):
            if j!=i and M[j][i]:
                t=M[j][i]
                M[j]=[a-t*b for a,b in zip(M[j],M[i])]
    ans=boundary+rho*P({key:row[-1] for key,row in zip(keys,M) if row[-1]})
    assert ans.lap()==rhs
    return ans

t2=solve(-F(2,45)*u*(1-u*u*u*u),-F(2,9)*u*s)
d1=F(1,3)*q
d2=-2*t2.d(0)-sum(q0.d(i)*q0.d(i) for i in (1,2))
A1=-F(3,2)*d1
A2=-F(3,2)*d2+F(15,8)*d1*d1
B1=-F(1,2)*d1
B2=-F(1,2)*d2+F(3,8)*d1*d1

def div(a): return sum(p.d(i) for i,p in enumerate(a))
def L1(p):
    return div([A1*p.d(0)+sum(q0.d(i)*p.d(i) for i in (1,2))]+
        [B1*p.d(i)+q0.d(i)*p.d(0) for i in (1,2)])
def L2(p):
    return div([A2*p.d(0)+sum((t2.d(i)+A1*q0.d(i))*p.d(i) for i in (1,2))]+
        [B2*p.d(i)+(t2.d(i)+A1*q0.d(i))*p.d(0)+
          q0.d(i)*sum(q0.d(j)*p.d(j) for j in (1,2)) for i in (1,2)])
one=P({(0,0,0):1})
l0=-F(1,6)*rho
l1=solve(F(1,18)*q*(1-u*u),-L1(l0))
b2=-F(1,6)*(F(1,9)*q*q*(1-u*u)+F(1,45)*(1-u*u)*(1-u*u)*(3*u*u+1)) + F(1,6)*q*(x*l1.d(1)+y*l1.d(2))
l2=solve(b2,-L1(l1)-L2(l0))
cen=lambda p:p.get((0,0,0),0)
a,b=cen(l2),cen(t2.d(0))
print('T2', t2)
print('L1',l1)
print('phi2(0), T2_u(0):',a,b)
print('relative slope:',6*a-b,float(6*a-b))
