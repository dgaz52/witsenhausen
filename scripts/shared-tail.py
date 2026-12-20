"""Interval checks for the shared receiver estimate. Requires python-flint 0.9.0."""
from flint import arb as R, ctx
if not __debug__: raise RuntimeError('Enable assertions')
ctx.prec=232
C=(2*R.pi()).rsqrt()
def Q(x): return (x/R(2).sqrt()).erfc()/2
def phi(x): return C*(-x*x/2).exp()
def density(x): return phi(x/5)/5
z=R('57.55')
a=R('63.55')
L=R('0.08')/R('1.85')
s0=R('53.995')
s1=R('54.012')
m=R('54.039')
d=R('62.395')
lowcut=R('49.439')

# Positive outer-band displacement from the retained energy comparison.
R0=R('0.166922310095540647682618268095167548812540224030075')
U0=R('0.1669223100955406476826182680959559264')
E=U0-R('5.24e-31')-R0+R('2e-52')+R('1e-37')
cap=R('1e-27')/R('0.00874')+((E/2+R('9e-53'))/R('0.00874')).sqrt()
a0,a1=R('49.441'),R('49.511')
assert Q(a0/5)-Q(a1/5)>R('3e-24')
assert cap**2 < (Q(a0/5)-Q(a1/5))*R('0.003')**2
# Last reference row, with all modes of degree at least two bounded by their l1 sum.
v=R('49.4400840507420157937557022706')
A=R('54.1218426318845736607520166114')
B=R('0.1173939480802657946556914699')
rest=R('0.002019')
assert v-R('0.0003')>lowcut and v+R('0.0003')<a0
assert A-B-rest-R('0.003')-L*(a1-lowcut)>s0
assert A+B*(2*(a1-v)/(z-v)-1)+rest+R('0.003')<s1
assert Q(R('49.441')/5)-Q(R(51)/5)>R('2.1e-23')
assert Q(z/5)<R('6e-31')
rate=lowcut/5**2-L*(R('61.5')-s0)
assert rate>0 and s1+L/rate<m
assert s1+L*(a-lowcut)<R('54.75')
assert s1+L*(51-lowcut)<R('54.22')
def share(old_dist,tail_dist):
    p=R('2.1e-23')*phi(old_dist)
    return p/(p+R('6e-31')*phi(tail_dist))
assert s0-R('3.8')>50 and R('54.75')+R('3.8')<R('58.6')
rho=R('0.99')
assert share(R('4.8'),R(0))*(1-2*Q(R('3.8')))>rho
cells=[]
for i in range(1100):
    y=56+R(i)/200
    v=y+R(1)/200
    gap=y-R('54.75') if i<=514 else d-v
    assert gap>0
    cells.append((y,share(v-s0,gap)))
for i in range(116):
    t=d+R(i)/100
    w=t+R(1)/100
    loss=(t-m)**2*sum(r*phi(w-y) for y,r in cells)/200
    assert t<a and (t-z)**2+25*loss>(a-z)**2
assert w>a
den=25+1/rho
cut=(a*den.sqrt()+5*m)/(den.sqrt()+5)
assert z<cut<a
def charge(u,v,b):
    return ((25+b*b)*(Q(u/5)-Q(v/5))
           +25*((u-2*b)*density(u)-(v-2*b)*density(v)))
delta=2*(charge(z,cut,m)/den+charge(cut,a,a)/25)
ref=R('0.166922310095540647682618268095167548812540224030075')
value=ref+delta-R('1e-37')-R('3.8e-52')
print('additional cost',delta)
print('conditional lower enclosure',value)
assert value>R('0.16692231009554064768261826809585879283')

assert delta>R('6.91244123404773e-31')
