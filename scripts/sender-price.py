"""Pass the pinned Upper.py as first argument. Requires python-flint 0.9.0."""
import ast,hashlib,sys
from pathlib import Path
from flint import arb as R, arb_mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
raw=Path(sys.argv[1]).read_bytes().replace(b'\r\n',b'\n')
assert hashlib.sha256(raw).hexdigest()=='01ffe8da3f0f2e251cc02a6abaa0d16ab1d2faee7701e755690cdfbcc320c848'
inputs={s.targets[0].id:ast.literal_eval(s.value) for s in ast.parse(raw).body
        if isinstance(s,ast.Assign) and s.targets[0].id in ('Q','C')}
q,rows=inputs['Q'],inputs['C']
ctx.prec=248
N,G,H=50,120,96
scale=10**42
K=(2*R.pi()).rsqrt()
def density(x): return K*(-x*x/2).exp()
assert len(rows)==len(q)==10 and all(v==0 for v in rows[0][::2])
assert 81*scale<q[-1]<82*scale
rule=[R.legendre_p_root(N,i,weight=True) for i in range(N)]
atoms=[]
base=R(0)
for i,co in enumerate(rows):
    assert abs(co[0])<76*scale
    assert sum(abs(c)*5**j for j,c in enumerate(co) if j)<scale
    a,b=(-q[0] if i==0 else q[i-1]),q[i]
    assert 0<b-a<12*scale
    for z,w in rule:
        assert w>0 and -1<z<1
        x=(a+b+(b-a)*z)/(2*scale)
        t=sum(c*z.legendre_p(j) for j,c in enumerate(co))/scale
        p=w*(b-a)/(10*scale)*density(x/5)
        assert abs(t)<77 and p>0
        base+=(1 if not i else 2)*p*(t*t+(x-t)**2/25)
        atoms.append((t,p))
        if i: atoms.append((-t,p))
assert sum(p for t,p in atoms)<2
A=sorted(atoms,key=lambda pair:float(pair[0]))
assert all(t<u for (t,p),(u,r) in zip(A,A[1:]))
def bracket(y):
    masses=[p*density(y-t) for t,p in A]
    threshold=sum(masses)/50
    def endpoint(ordered):
        total=R(0)
        for (t,p),weight in ordered:
            if not total+weight < threshold: return t
            total+=weight
        raise ValueError("empty")
    return endpoint(zip(A,masses)),endpoint(zip(reversed(A),reversed(masses)))
limits=[bracket(j) for j in range(H+1)]
diameters=[v-u for (u,_),(_,v) in zip(limits,limits[1:])]
diameters.append(A[-1][0]-limits[-1][0])
print('tilt diameters up to',max(float(z) for z in diameters),flush=True)
assert all(z<12 for z in diameters)
strip=R(1)/5
assert R(48)/50*(6*strip).cos()-R(2)/50>R(1)/6
B=120
L=H*G//B
assert B*L==H*G
def geom(a,r,n):
    result=[a]
    for _ in range(n-1): result.append(result[-1]*r)
    return result
F=arb_mat([geom(p*(-t*t/2+t/G).exp(),(t/G).exp(),B) for t,p in atoms])
def mixed(deg):
    return arb_mat([geom(t**deg,(t*B/G).exp(),L) for t,p in atoms]).transpose()*F
P,M=mixed(0),mixed(1)
gain=R(0)
for j in range(H*G):
    u=divmod(j,B)
    assert P[u]>0
    gain+=density(R(j+1)/G)*M[u]**2/P[u]
price=base-2*gain/G
print('price',price,flush=True)
alias=2*12*77**2*(strip**2/2).exp()/((2*R.pi()*strip*G).exp()-1)
nodes=19*(1+2*H)*10**6*10/R(5)**(2*N)
h=R(81)/5
outside=2*density(h)*(h+(1+77**2)/h)
print('alias',alias,'source',nodes,'tails',outside)
tailgain=4*77**2*density(R(19))/19
upper=price+alias+nodes+outside+tailgain
assert 6*K/5*(R('14.4')**2/50).exp()<31
assert K*(R(1)/2).exp()<1
assert 31*(77**2+35**2)<10**6
assert 31*3*77**2<10**6
assert upper<R('0.166922310095540647682618268095949385256673596196106783')
print('tailgain',tailgain)
print('upper',upper)

assert price<R('0.166922310095540647682618268095949385256673596196106782326')
assert alias<R('4.70e-61') and nodes<R('4.65e-60')
assert outside<R('3.13448e-55') and tailgain<R('2.03e-76')
