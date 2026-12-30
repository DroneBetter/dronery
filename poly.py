from dronery.common import*
from dronery.surd import nicediv,surd
from dronery.ntt import fixlen
from dronery.matrix import mat,matmul,inverse,chartuple,reduceRowEchelon,augment,deaugment,idmat,dbgatrix
from operator import __add__,__neg__,__sub__,__mul__,__floordiv__,__truediv__,__eq__,__or__,__gt__
from collections.abc import Callable

def shed(f,l,i): #like a snake, not a garden building
  if type(l)==list:
    l.reverse()
    while l:
      (y,i)=f(i,l.pop())
      yield y
  else:
    for j in l:
      (y,i)=f(i,j)
      yield y
antidiagonal=lambda x,y,d,valx=0,valy=0: (max(d+1-y,0),min(d+1-0,x))#(max(d+1-y,valx),min(d+1-valy,x)) #d being index

def trim(*a): #a little bit off the top (only the leading zeros)
  for i in range(min(map(lambda p: 1 if type(p)==int else len(p),a))):
    if any(map(lambda a: a if type(a)==int else a[i],a)): break
  else: raise(ValueError(a,'what the heck'))
  return(tap(lambda a: (a,) if type(a)==int else a[i:],a))
deg=lambda p: len(p)-1 #for convenience
sups='⁰¹²³⁴⁵⁶⁷⁸⁹'
sup=lambda i,supss=True: ''.join(map(lambda n: sups[int(n)],str(i))) if supss else '**'+str(i)
desup=lambda s: ''.join(map(lambda s: '**'+''.join(map(compose(sups.index,str),s)) if s[0] in sups else s,Y(lambda f: lambda t,s,m,i: (f(t+(s[:i],),s[i:],not m,0) if (g:=s[i] in sups)!=m and (t or i) else f(t,s,g,i+1)) if i<len(s) else t+bool(s)*(s,))((),s,False,0)))
denom=lambda p: lcm(*map(denom,p)) if isinstance(p,Iterable) else p.denominator if type(p)==frac else 1

#bell=lambda n: smp(lambda k: subset(n,k),range(n+1))
bell=cache(lambda n: int(not n) or smp(lambda k: comb(n-1,k)*bell(k),range(n)))
#touchard=lambda n: polynomial(tap(lambda k: subset(n,k),range(n+1)))
#touchard=cache(lambda n: polynomial(not n) or x*smp(lambda k: comb(n-1,k-1)*touchard(k-1),range(1,n+1)))
#touchard=cache(lambda n: polynomial(not n) or x*((c:=1)+sum((c:=c*(n-k)//k)*touchard(k) for k in range(1,n))))
#touchard=lambda n: polynomial(Y(lambda f: lambda k,p,o: o if k>n else f(k+1,(md:=moddiv(p,x-k))[1],o+(md[0][0],)))(2,polynomial((1,)*(n-1)),(0,1))) #very slow and bad
#touchard=lambda n: polynomial(Y(lambda f: lambda k,p,o: o if k>n else f(k+1,(md:=Y(lambda f: lambda p,d: (p[0],d) if len(p)==1 else f((p[1]+k*p[0],)+p[2:],d+(p[0],)))(p,()))[1],o+(md[0],)))(1,(1,)+(0,)*(n-1),(0,))) #beats out the one that computes all the subset numbers separately for n>(about 512); from https://scholars.iwu.edu/ws/portalfiles/portal/39727279/fulltext.pdf
touchard=lambda n: polynomial(rtouchard(n))

def rtouchard(n,r=0,kLo=None,kHi=None,inp=None):
  '''actually slightly more powerful than its name suggests
  n is the degree of the input polynomial
  r makes it generate r-subset numbers
  rtouchard(n,r,kLo,kHi) = rtouchard(n,r)[kLo:kHi+1]
  inp lets it change-of-basis arbitrary polynomials into polychooses
  '''
  if kLo==None: kLo=r
  if kHi==None: kHi=n
  if kLo>kHi: return []
  if kHi<r: return [0]*(kHi-kLo+1)

  # recenter at kLo; one extra leaf is needed unless kHi==n
  lo=max(kLo,r)
  hi=min(kHi,n)
  if hi<lo: return [0]*(kHi-kLo+1)

  n-=r-1
  s=lo-r
  m=hi-r+1+(hi<n)
  L=m.bit_length()

  tree=[(-r-s-k,1) for k in range(m)]

  mul=lambda a,b: [sum(a[j]*b[i-j] for j in range(max(i+1-len(b),0),min(i+1,len(a)))) for i in range(len(a)+len(b)-1)]
  for d in range(L - 1, 0, -1):
    for j in range(1,1<<d):
      if (j-1)*m>>d < (q:=(2*j-1)*m>>d+1) < (b:=j*m>>d):
        tree[b-1]=mul(tree[b-1],tree[q-1])

  # root occupies tree[-1]
  if inp!=None: assert len(inp)==n
  tree[-1]=[0]*(n-1)+[1] if inp==None else list(inp)

  def divmod(p,q):
    _divmod=lambda r,p: (r,p) if len(p)<len(q) else _divmod([p[-1]]+r,p[:-len(q)]+[a-p[-1]*b for a,b in zip(p[-len(q):-1],q[:-1])])
    return _divmod([],p)

  def prod(a,b):
    if b-a==1: return (-r-a,1)
    m=(a+b)//2
    return mul(prod(a,m),prod(m,b))
  if s: tree[-1]=divmod(tree[-1],prod(0,s))[0]

  # split forwards through the recentered tree
  for d in range(L):
    for j in range(1<<d,0,-1):
      if (j-1)*m>>d < (q:=(2*j-1)*m>>d+1) < (b:=j*m>>d):
        tree[b-1],tree[q-1] = divmod(tree[b-1],tree[q-1])

  return polynomial([0]*max(r-kLo,0)+[tree[k][0] for k in range(hi-lo+1)]+[0]*max(kHi-n,0))

subbell=lambda n: smp(lambda k: choose(~k,~n)*bell(k),range(n+1))
#Bell polynomials; copying SymPy for now
bellY=lambda n,k,x: sum(starmap(lambda m,c: x[m]*c*bellY(n+~m,k-1,x[:n-k-m+1]),enumerate(redumulate(lambda c,m: c*(n+~m)/(m+1),range(n-k),frac(1))))) if n and k else not (n or k) #mth value of c is choose(n-1,m) #à la Mathematica's name; conventionally the 'partial/incomplete Bell polynomials'
bellM=lambda n,x: smp(lambda k: bellY(n,k,x[:n-k+1]),range(n+1)) #M for multivariate
#note that the Y polynomials of Riordan are actually the M polynomials here

bernoulli=lru_cache(lambda n,x=0: (1,x-frac(1,2))[n] if n<2 else (x or ~n&1) and smp(lambda k: choose(n,k)*bernoulli(n-k)*x**k,range(n+1)) if x else smp(lambda k: frac(choose(n,k),k+~n)*bernoulli(k),range(n))) #x determines whether upper-inclusive (may make bernoulli polynomial function next) #non-recursive form: lambda n: smp(lambda k: frac(smp(lambda r: (-1)**r*choose(k,r)*r**n,range(k+1)),k+1),range(n+1))
ordinoulli=lambda n,x=1: bernoulli(n,x)*fact(n)
gregory=lru_cache(lambda n: smp(lambda k: frac((-1)**k,k)*gregory(n+1-k),range(2,n+2)) if n else 1)
A002206=lambda n: gregory(n+1).numerator
A002207=lambda n: gregory(n+1).denominator
subsetWard=lambda n,k: subset2(n+k,k)
'''
Nørlund ("generalised Bernoulli") numbers
#norlund(n,r) = B_n^{(r)} = [x^n/n!](x/(e^x-1))^r
#see p. 16 of https://arxiv.org/abs/2504.16965
#equals frac((-1)**n*cycle(r,r-n),choose(r-1,n)) but allows evaluation for n>=r also
#that is, cycDiag=lambda k,n: (-1)**k*norlund(k,n)*choose(n-1,k) would be cycle(n,n-k)
'''
#norlund=lambda n,r: smp(lambda k: (-1)**k*subset(n,k)*smp(lambda l: choose(r,l)*smp(lambda m: choose(~m,~l)*frac(cycle(k+m,m),choose(k+m,m)),range(l+1)),range(k+1)),range(n+1)) #this is that paper's theorem 9 (very suspicious)
norlund=lambda n,r: smp(lambda k: (-1)**k*subset(n,k)*frac(cycle(k+r,r),choose(k+r,r)),range(n+1)) #known prior to Kruchinin in sequences like A191577
norlund=lambda n,r: smp(lambda k: (-1)**k*rising(r,k)*frac(subset2(n+k,k),falling(n+k,k)),range(n+1)) #theorem 8
#norlund=lambda n,r: smp(lambda k: (-1)**k*frac(rising(r,k),rising(n+1,k))*subsetWard(n,k),range(n+1)) #another way of writing theorem 8
norlundPoly=lambda n,r: smp(lambda i: choose(n,i)*norlund(n-i,r)*x**i,range(n+1)) #B_n^{(r)}(x) = [t^n/n!](t/(e^t-1))^r*e^{x*t}
def norlundPolys(r,deg): #tuple of Nørlund polynomials (B_0^{(r)}(x),...,B_{deg-1}^{(r)}(x))
  Ar=((1-x**(2*deg-1))/tap(lambda k: frac(1,fact(k+1)),range(deg))).pow(r,x**(deg))
  return tap(lambda m: polynomial(lap(lambda a: Ar[m-a]/fact(a),range(m+1)))*fact(m),range(deg))
#allows for cool things like https://math.stackexchange.com/a/5108126;
#>>> r=3;print(stratrix(tap(lambda m: tap(lambda n: stratrix((smp(lambda k: choose(n+r-1-k,r-1)*k**m,range(1,n+1)),frac(fact(m),fact(m+r))*norlundPoly(m+r,r)(n+r)-smp(lambda i: (-1)**(m+r-i)*multichoose(n,i)*frac(fact(m),fact(m+r-i))*norlund(m+r-i,r-i),range(r)))),range(8)),range(8)),dims=2))
norlundB=lambda n,r,x=None: norlund(n,r) if x==None else norlundPoly(n,r)(x) #equivalent to Mathematica's NorlundB

class polynomial:
    def __init__(p,*l):
        p.internal=tuple(charpoly(l[0])) if type(l[0])==mat else tuple(reduce(polynomial.__mul__,l[0])) if type(l[0])=='polyprod' else sum(starmap(lambda i,c: c*chooseby(i),enumerate(l[0]))) if type(l[0])==polychoose else l[0].internal if type(l[0])==polynomial else (lambda t: t[:len(t)-next(filter(t[::-1].__getitem__,range(len(t))))] if any(t) else (0,))(tuple(l[0]) if len(l)==1 and isinstance(l[0],Iterable) else tuple(l)) #do not add  (too many problems)
    valx=lambda p: next(filter(p.__getitem__,range(len(p))),0)
    __iter__=lambda p: iter(p.internal)
    __call__=lambda p,x: reduce(lambda r,c: (r[0]*x,r[1]+c*r[0]),p,(idmat(l:=len(x)),mat(((0,)*l,)*l)))[1] if type(x)==mat else reduce(lambda r,c: r*x+c,reversed(p),0)
    __repr__=lambda p,sups=True,x='x',frac=True: (lambda de,t: '('*(t!=1!=de)+(''.join(starmap(lambda i,c: (lambda n,d: bool(n)*(('-' if type(n)!=polynomial and sgn(n)==-1 else '+'*any(p[:i]))+('('+str(n)+')' if type(n)==polynomial else str(abs(n))*(abs(n)!=1 or not i))+'*'*(i and (type(n)==polynomial or abs(n)!=1))+(x+sup(i,sups)*(i>1))*bool(i)+(d!=1)*('/'+str(d))))(*((c,1) if type(c)==polynomial else (int(de*c),1) if frac else (c.numerator,c.denominator) if type(c)==Fraction else (c,1))),enumerate(p))) if t else '0')+(')'*(t!=1)+'/'*(1+(0 and not gcd(p)%1))+str(de))*(1!=de))(denom(p) if frac else 1,smp(bool,p))
    __len__=lambda p: len(p.internal)
    deg=lambda p: len(p)-1
    __getitem__=lambda p,i: polynomial(p.internal[i]) if type(i)==slice else int(i<len(p)) and p.internal[i%len(p)]
    pop=lambda p,i=-1: p.internal.pop(i)
    __add__=lambda a,b: a+polynomial(b) if isinstance(b,Number) else polynomial(chain(starmap(__add__,zip(a,polynomial(b))),a[len(b):])) if len(a)>=len(b) else polynomial.__add__(b,a)
    __neg__=lambda p: polynomial(-p if isinstance(p,Number) else map(__neg__,p))
    __sub__=lambda a,b: a+polynomial.__neg__(b)
    __rsub__=lambda a,b: -a+b
    __mul__=lambda a,b,trans=False,m=None: a*polynomial(b) if isinstance(b,Number) else polynomial(ntt.convolve(a,b,pad=True,m=m) if trans else (0,)*(polynomial.valx(a)+polynomial.valx(b))+tap(lambda i: smp(lambda j: a[j]*b[i-j],range(*antidiagonal(len(a),len(b),i,polynomial.valx(a),polynomial.valx(b)))),range(polynomial.valx(a)+polynomial.valx(b),len(a)+len(b)-1)))
    __radd__=__add__
    __rmul__=__mul__
    __pow__=lambda a,n: squow(a,n,__mul__,polynomial(1))#funcxp(a.__mul__,n)(polynomial(1))
    pow=lambda a,n,m=None: a**n if m==None else squow(a,n,lambda a,b: a*b%m,polynomial(1))#funcxp(a.__mul__,n)(polynomial(1))
    __rtruediv__=lambda a,b: polynomial.__truediv__(b,a)
    __bool__=lambda p: p!=0
    __mod__=lambda p,q: polynomial(p)%polynomial(q) if int in {type(p),type(q)} else Y(lambda f: lambda p: polynomial(p) if len(p)<len(q) else f(p[:-len(q)]+tap(__sub__,p[-len(q):-1],tap(frac(p[-1],q[-1]).__mul__,q.internal[:-1]))))(p.internal) if len(q)>1 else p if q else ValueError('cannot modulo by zero polynomial')
    __rmod__=lambda q,p: polynomial(p)%q
    moddiv=lambda p,q,little=False: Y(lambda f: lambda r,p: (polynomial(p),polynomial(r)) if len(p)<len(q) else f((pi:=frac(p[-1],q[-1]),)+r,p[:-len(q)]+tap(__sub__,p[-len(q):-1],map(pi.__mul__,q.internal[:-1]))))((),p.internal)
    __floordiv__=lambda p,q: p.moddiv(q)[1]
    gcd=lambda p,q: q.gcd(p) if len(p)<len(q) else polynomial.gcd(q,(lambda p: p and p/glccdm(*p))(p%q)) if deg(q) else x/x if q else p
    lcm=lambda p,q: p*q/p.gcd(q)
    __truediv__=lambda p,q,frac=True: p*Fraction(1,q) if isinstance(q,Number) else p and (lambda p,q: polynomial(shed(lambda r,i: (lambda d: (d,tarmap(lambda c,p: p-c*d,zip_longest(q[1:],r[1:]+(0,),fillvalue=0))))(nicediv(r[0],q[0],frac)),range(len(p)+1-len(q)),p)))(*trim(p,q))
    __nicediv__=lambda p,q: p/q if type(q)!=polynomial else TypeError('do not nicediv polynomial by polynomial') #nicediv is meant to be guaranteed exact while truncating polynomial division is not that
    infdiv=lambda p,q,frac=True: polyfrac(p,q,frac=frac) #shed(lambda r,i: (lambda d: (d,tarmap(lambda c,p: p-c*d,zip_longest(q[1:],r[1:]+(0,),fillvalue=0))))(nicediv(r[0],q[0],frac)),count(),p)
    __eq__=lambda a,b: len(a)==1 and a[0]==b if type(b)==int else a.internal==(b.internal if type(b)==polynomial else b)
    __lshift__=lambda p,n: polynomial((0,)*n+p.internal)
    __rshift__=lambda p,n: polynomial(p.internal[n:])
    abs=lambda p: next(map(sgn,filter(id,p.internal)))*p

    diff=lambda p: polynomial(starmap(__mul__,enumerate(p[1:],start=1)))
    inte=lambda p: polynomial(0,*starmap(rFraction,enumerate(p,start=1)))
    differences=lambda p: polynomial(matmul((p,),tap(lambda n: tap(lambda k: k<n and choose(n,k),range(len(p))),range(len(p))))[0]) #polynomial(polychoose(p)[1:]) #outputs b(n) = a(n+1)-a(n), gf multiplication by (1-x)/x
    partialSums=lambda p: polynomial(matmul((p,),tuple(redumulate(lambda r,n: (0,bernoulli(n))+tarmap(lambda i,c: c*frac(n,i+2),enumerate(r[1:n+1]))+(0,)*(deg(p)-n),range(1,len(p)),(0,1)+(0,)*deg(p))))[0]) #polynomial((0,)+polychoose(p)) #upper-exclusive, multiplication by x/(1-x)

    gf=lambda p: sum(starmap(lambda k,c: (1-x)**(deg(p)-k)*tap(lambda i: eulerian(k,i),range(k+1))*c,enumerate(p)))#remember to fixlen(tuple(),len(p)) if converting it from poly #returns only numerator (where denominator is (1-x)**(deg(p)+1))
    #gf(p)[j] = smp(lambda k: smp(lambda i: (-1)**(j-i)*choose(deg(p)-k,j-i)*eulerian(k,i),range(k+1))*p[k],range(len(p)))
poly=polynomial
valx=lambda p: next(filter(lambda i: p[i],range(len(p))),-1)
numpoly=lambda num: sum(starmap(lambda k,c: chooseby(len(num)-1)(x+len(num)+~k)*c,enumerate(num))) #given a numerator of a generating function, returns the polynomial expanson of the sequence with which it corresponds
def lagrange(p,N=None,egf=False,unrev=False): #requires p[0]=0,p[1]=1
    #adapted from Peter Luschny's prog from https://oeis.org/A394560
    if isinstance(p,Iterable):
        N=len(p)-1
        pp=p
        p=pp.__getitem__
    yield 0
    c=[1];h=[1]
    for k in (count(1) if N==None else range(1,N+1)):
        for n in (range if unrev else revange)(k): c[n]=dot((1+x)**(n+1),h,c[n::-1]) if egf else dot(h,c[n::-1]) #equivalently, c=fixlen(list(polynomial.__mul__(h,c)),k) #replacing revange with range might be interesting
        yield c[k-1]
        if N==None or k<N: c.append(0);h.append(-smp(lambda j: choose(k,j)*frac(p(j+1),j+1)*h[k-j] if egf else p(j+1)*h[k-j],range(1,k+1)))

add2=lambda a: lambda b: a+b
hypergeometric=lambda p,q,egf=True: sum(redumulate(__mul__,map(lambda i: x/(i+1)**egf*prod(map(add2(i),p))/prod(map(add2(i),q)),range(-int(max(filter(lambda p: p==int(p)<=0,p))))),x/x)) #finite expansions only #egf is equivalent to appending a 1 to q
nicergeometric=lambda p,q: sum(redumulate(lambda r,i: r*x*prod(map(add2(i),p))/prod(map(add2(i),q)),range(1,-int(max(filter(lambda p: p==int(p)<0,p)))),x/x)) #upperexclusivebrained

en=lambda n: smp(lambda k: x**k/fact(k),range(n+1))*x/x #=exp(x)*Gamma(n+1,x)/n! #https://mathworld.wolfram.com/ExponentialSumFunction.html

class polychoose:
  def __init__(p,*l):
    p.internal=(tuple(polychoose(polynomial(l[0]))) if type(l[0])=='polyprod' else
                tap(__mul__,rtouchard(d:=deg(l[0]),inp=l[0]),scan(__mul__,range(1,d+1),1)) if type(l[0])==polynomial else
                #formerly:
                #matmul((l[0],),tuple(redumulate(lambda r,i: tap(int.__mul__,(1+x)*r,range(i+1))+(0,)*(d-i),range(1,(d:=deg(l[0]))+1),(1,)+(0,)*d)))[0] if type(l[0])==polynomial else #matrix is inverse(tap(lambda r: tuple(r)+(0,)*(len(p)-len(r)),redumulate(lambda r,i: r*(x-i)/(i+1),range(deg(p)),x/x)))
                l[0].internal if type(l[0])==polychoose else (lambda t: t[:len(t)-next(filter(t[::-1].__getitem__,range(len(t))))] if any(t) else (0,))(tuple(l[0]) if len(l)==1 and isinstance(l[0],Iterable) else tuple(l)))
  __iter__=lambda p: iter(p.internal)
  #__call__=lambda p,x: sum(starmap(lambda i,c: c*choose(x,i),enumerate(p)))
  __call__=lambda p,x: reduce(lambda s,i: (s[0]+(b:=nicediv(s[1]*(x-i+1),i))*p[i],b),range(1,len(p)),(p[0] if len(p) else 0,1))[0] #you see choose(x,i) = choose(x,i-1)*(x-i+1)/i
  __repr__=lambda p,sups=True,x='x',frac=True: (lambda de,t: '('*(t!=1!=de)+(''.join(starmap(lambda i,c: (lambda n,d: bool(n)*(('-' if sgn(n)==-1 else '+'*any(p[:i]))+str(abs(n))*(abs(n)!=1)+'*'*(abs(n)!=1)+'c('+x+','+str(i)+')'+(d!=1)*('/'+str(d))))(*((int(de*c),1) if frac else (c.numerator,c.denominator) if type(c)==frac else (c,1))),enumerate(p))) if t else '0')+(')'*(t!=1)+'/'*(1+(0 and not gcd(p)%1))+str(de))*(1!=de))(denom(p) if frac else 1,smp(bool,p))
  __bool__=lambda p: p!=0
  __len__=lambda p: len(p.internal)
  __getitem__=lambda p,i: polychoose(p.internal[i]) if type(i)==slice else int(0<=i<len(p)) and p.internal[i]
  pop=lambda p,i=-1: p.internal.pop(i)
  __add__=lambda a,b: a+polychoose(b) if isinstance(b,Number) else polychoose(starmap(__add__,zip_longest(a,polychoose(b),fillvalue=0)))
  __neg__=lambda p: polychoose(-p if isinstance(p,Number) else map(__neg__,p))
  __sub__=lambda a,b: a+polychoose.__neg__(b)
  __rsub__=lambda a,b: -a+b
  __mul__=lambda a,b: polychoose(polynomial(a)*polynomial(b)) #lambda a,b: sum(starmap(lambda i,j: chooseprod(i,j)*a[i]*b[j],product(range(len(a)),range(len(b)))))
  __radd__=__add__
  __rmul__=__mul__
  __pow__=lambda a,n: squow(a,n,__mul__,polychoose(1))#funcxp(a.__mul__,n)(polynomial(1))
  __rtruediv__=lambda a,b: polychoose.__truediv__(b,a)
  __truediv__=lambda a,b,frac=True: a*Fraction(1,b) if isinstance(b,Number) else polychoose(polynomial.__truediv__(polynomial(a),polynomial(b),frac))
  __eq__=lambda a,b: len(a)==1 and a[0]==b if type(b)==int else a.internal==(b.internal if type(b)==polynomial else b)
  __lshift__=lambda p,n: polychoose((0,)*n+p.internal)
  __rshift__=lambda p,n: polychoose(p.internal[n:])
  abs=lambda p: next(map(sgn,filter(id,p.internal)))*p

  diff=lambda p: polychoose(matmul((p,),tuple(redumulate(lambda r,i: (frac((-1)**i,i+1),)+r[:-1],range(len(p)),(0,)*len(p))))[0]) #polychoose(polynomial(p).diff())
  inte=lambda p: polychoose(matmul((p,),tuple(redumulate(lambda r,i: (0,gregory(i+1))+r[1:-1],range(len(p)),(0,)+(1,)+(0,)*deg(p))))[0]) #polychoose(polynomial(p).inte())
  differences=lambda p: p>>1
  partialSums=lambda p: p<<1

x=polynomial(0,1);c=polychoose(0,1) #for convenience

#fit=lambda *t: polynomial(tap(rgetitem(0),matmul(inverse(tap(lambda n: tap(lambda k: n[0]**k,range(len(t))),t)),tap(lambda n: (n[1],),t)) if type(t[0])==tuple else matmul(inverse(tap(lambda n: tap(lambda k: n**k,range(len(t))),range(len(t)))),tap(lambda n: (n,),t)))) #O(n**3)
fit=lambda *t: (lambda t: smp(lambda n: polynomial(prod(map(lambda k: (k[0]-x)/(k[0]-t[n][0]),t[:n]+t[n+1:])))*t[n][1],range(len(t))))(t if type(t[0])==tuple else tuple(enumerate(t))) #O(n**2) (thank you Lagrange)
def fit(*t):
  if type(t[0])!=tuple: t=tuple(enumerate(t))
  p=polynomial(prod(map(lambda k: k[0]-x,t)))
  return smp(lambda n: (pp:=p/(t[n][0]-x))/pp(t[n][0])*t[n][1],range(len(t))) #O(n**2) (thank you Lagrange)
ϑp=8 #precision for theta functions
f=lambda a,b=None: f(a,-a**2) if b==None else smp(lambda n: a**choose(n+1,2)*b**choose(n,2),range(1-ϑp,ϑp))
g=lambda a,b=None,c=0: f(a,-a**2) if b==None else smp(lambda n: (d:=c+a*choose(n+1,2)+b*choose(n,2))>=0 and x**d,range(1-ϑp,ϑp))
ψ=lambda x: smp(lambda n: x**choose(n,2),range(1,ϑp)) #f(x,x**3)
ϑ_2=lambda x: 2*ψ(x**2) #actually ϑ₂(x)/⁴√x=f(1,x**2)=2*f(x**2,x**6)
ϑ_3=lambda x: 1+2*smp(lambda n: x**n**2,range(1,ϑp)) #f(x,x) #Ramanujan called this φ(x)
Φ=lambda x: smp(lambda n: (-1)**n*x**(x*(3*n-1)>>1),range(1-ϑp,ϑp)) #f(-x,-x**2)
χ=lambda x: reduce(lambda r,i: (r*i)[:ϑp],map(lambda i: 1+x**(2*i+1),range(ϑp))) #ϑ_3(x)/Φ(-x)

chooseby=lambda k: reduce(lambda r,i: r*(x-i),range(k),x/x)/fact(k) #polynomial, chooseby(k)(n) is choose(n,k)
multichooseby=lambda k: reduce(lambda r,i: r*(x+i),range(k),x/x)/fact(k) #polynomial, chooseby(k)(n) is choose(n,k)
#chooseby=lambda k: prod(map(lambda i: i*(k-1-i)+x*(x+1-k),range(k>>1)),x/x)/fact(k)*(x-(k>>1))**(k&1)
chooseprod=lambda n,m: polychoose((0,)*max(n,m)+tap(lambda i: choose(n,i-m)*choose(i,n),range(max(n,m),n+m+1))) #polychoose expansion of choose(x,n)*choose(x,m) (${x\choose n}\cdot{x\choose m}=\sum_{i=m}^{n+m}({n\choose i}\cdot{m+i\choose n}\cdot{x\choose i})$)
#chooseprod=lambda n,m: polychoose((0,)*max(n,m)+tap(lambda i: choose(max(n,m),i-min(n,m))*choose(i,max(n,m)),range(max(n,m),n+m+1))) #more symmetrical

#egfexp=lambda f: lambda n: fact(n)*smp(lambda p: frac(comb(len(p),*map(rgetitem(1),rle(p)))*prod(map(lambda k: frac(f(k),fact(k)),p)),fact(len(p))),accel_asc(n)) #you should never use this btw
def egfexp(f):
  ff=f.__getitem__ if isinstance(f,Iterable) else f.__call__
  l=[1]
  yield 1
  n=1
  while True:
    try: l.append(i:=(c:=1)*ff(n)+sum((c:=c*(n-k)//k)*ff(n-k)*l[k] for k in range(1,n))) #f[n] + sum(comb(n-1,k)*f[n-k]*l[k] for k in range(1,n))
    except: return
    yield i
    n+=1
#faa=lambda f,g,egf=False: lambda n: smp(lambda p: frac(f(len(p)),fact(len(p)) if egf else 1)*prod(map(g,p))*(comb(n,*p) if egf else 1)*comb(len(p),*map(rgetitem(1),rle(p))),accel_asc(n)) #Faà di Bruno is so cool
'''class faa: #original (simpler but less lazy) version
  def __init__(s,*f,egf=None):
    if egf==None and type(f[-1]) in {int,bool}:
      egf=f[-1]
      f=f[:-1]
    s.egf=egf
    if len(f)==2: (f,g)=f
    else: f,g=f[0],faa(*f[1:],egf=egf) #
    s.ff=f.__getitem__ if isinstance(f,Iterable) else f.__call__
    s.gg=g.__getitem__ if isinstance(g,Iterable) else g.__call__
    s.fVal=0 #will become f's valuation (first nonzero coeff index)
    s.fff=[]
    s.l=[]
    s.out=[]
  def grow(s,n):
    s.fff.append(c:=s.ff(n))
    if c and not s.fVal: s.fVal=n
    s.l.append(i:=(c:=1)*s.gg(n)+x*sum((c:=c*(n-k)//k)*s.gg(n-k)*s.l[k] for k in range(1,n))
      if s.egf else
      (s.fVal<=1 and s.gg(n))+x*sum(s.gg(n-k)*s.l[k] for k in range(1,n)))
    s.out.append(o:=dot(s.fff[1:],i) if n else s.fff[0])
    return o
  def __getitem__(s,n):
    for k in range(len(s.out),n+1): s.grow(k)
    return s.out[n]
  __call__=__getitem__
  def __iter__(s):
    n=0
    while True:
      try: yield s[n]
      except: return
      n+=1'''


class faa:
  class _faa_row:
    def __init__(s,f,n):
      s.f,s.n,s.cache=f,n,{}

    __getitem__=lambda s,j: s.f._lcoef(s.n,j)

    __len__=lambda s: max(1,s.n)

    def __iter__(s):
      for j in range(len(s)): yield s[j]

  def __init__(s,*f,egf=None):
    if egf is None and type(f[-1]) in {int,bool}:
      egf=f[-1]
      f=f[:-1]
    s.egf=egf
    if len(f)==2: f,g=f
    else: f,g=f[0],faa(*f[1:],egf=egf)
    s.ff=f.__getitem__ if isinstance(f,Iterable) else f.__call__
    s.gg=g.__getitem__ if isinstance(g,Iterable) else g.__call__
    s.fVal=0
    s.gVal=None
    s.fff=[]
    s.ggg=[]
    s.l=[]
    s.out=[]

  def _gcoef(s,n):
    while len(s.ggg) <= n:
      k=len(s.ggg)
      c=s.gg(k)
      s.ggg.append(c)
      if k and c and s.gVal is None: s.gVal=k
    return s.ggg[n]

  def _lcoef(s,n,j):
    row=s.l[n].cache
    if j in row: return row[j]

    if j:
      while s.gVal is None and len(s.ggg)<=n//(j+1): s._gcoef(len(s.ggg))
      r=s.gVal
      if r is None or n<(j+1)*r:
        c=0
      else:
        lo,hi=j*r,n-r
        c=(b:=comb(n-1,lo))*s._gcoef(n-lo)*s.l[lo][j-1]+sum((b:=b*(n-k)//k)*s._gcoef(n-k)*s.l[k][j-1] for k in range(lo+1,hi+1))\
          if s.egf else sum(s._gcoef(n-k)*s.l[k][j-1] for k in range(lo,hi+1))
    else:
      c=s._gcoef(n)
    row[j]=c
    return c #updating row updates the cache

  def grow(s,n):
    s.fff.append(c:=s.ff(n))
    if c and not s.fVal: s.fVal=n
    s.l.append(s._faa_row(s,n))
    o=sum(s.fff[k]*s.l[n][k-1] for k in range(max(1,s.fVal),n+1) if s.fff[k]) if n else s.fff[0]
    s.out.append(o)
    return o

  def __getitem__(s,n):
    for k in range(len(s.out),n+1): s.grow(k)
    return s.out[n]
  __call__=__getitem__
  def __iter__(s):
    n=0
    while True:
      try: yield s[n]
      except: return
      n+=1

fae=lambda *f: faa(*f,egf=True)
#A048172=lambda n: egfexp(A058349)(n)-(n==0)-A058349(n)
A000262=egfexp(lambda n: n and fact(n))

from sympy import primerange,nextprime

try:
    from sympy import divisors as symvisors,factorint,primefactors
    divisors=lambda n: tuple(symvisors(n)) if type(n)==int else tap(lambda d: frac(d,n.denominator),symvisors(n.numerator)) if type(n)==frac else ValueError(str(n)+' is not integer or fraction')
    factorise=lambda n,primes=True,little=True: polyprod(n,little=little) if type(n)==polynomial else tuple(factorint(n).items()) if primes else tuple(divisors(int(n))) #tuple(factorint(m).keys())+(m,)
except:
    #factorise=lambda n: tuple(filter(lambda k: not n%k,range(1,n//2+1)))+(n,)
    factorise=lambda n,little=True: polyprod(n,little=little) if type(n)==polynomial else (lambda f: f+tap(lambda f: n//f,reversed(f[:-1] if isqrt(n)**2==n else f)))(tuple(filter(lambda a: not(n%a),range(1,isqrt(n)+1)))) #terrible but sufficient for time being (not reinventing the wheel of Atkin)

def kronecker(p,little=True,maxdeg=None): #highly inefficient but factorises rational-coefficiented polynomials
    denom=lcm(*map(lambda c: c.denominator if type(c)==frac else 1,p.internal))
    p=denom*p
    l=[]
    r=((),)
    i=0
    while i<=(deg(p)>>1 if maxdeg==None else maxdeg):
        if p(i):
            r=tarmap(tuple.__add__,product(r,map(lambda n: (n,),(f:=factorise(p(i),False))+tap(__neg__,f))))
            if i:
                for t in r:
                    d=fit(*enumerate(t[:i+1]))
                    if deg(d)==i:
                        m,f=moddiv(p,d)
                        if m==0:
                            d=d.abs() if little else d[::-1].abs()[::-1] #unfortunately more elegant for sign preservation for arbitrarily large x (little-endian enthusiasts we got too cocky)
                            l.append(d);p=f;r=((),);i=0;break
                else: i+=1
            else: i+=1
        else: l.append(d:=(x-i)*(-1)**little if i else x);p/=d;r=((),);i=0
    return(l+[f:=p/denom]*(f!=1))

multiplicitate=lambda p: (p//(g:=p.gcd(p.diff())),)+(() if deg(g)==0 else multiplicitate(g))
multiplicityStratify=lambda p: tarmap(polynomial.__truediv__,pairwise(m:=multiplicitate(p)+(1,)))

polyfactor=lambda p,little=False: (c:=tuple(charmap(lambda i,p: kronecker(p/glccdm(*p.internal),little)*(i+1),stilter(lambda i,p: deg(p)>0,enumerate(multiplicityStratify(p))))))+(reduce(lambda p,f: p//f,c,p),)

class polyprod:
    def __init__(p,*a,little=True):
        a=tuple(chap(lambda p: polyfactor(p,little),a))
        g,r=transpose(map(lambda p: (g:=glccdm(*p.internal),p/g),a))
        r=tuple(r)
        p.outerFactor=prod(g)/prod(map(denom,r))
        p.internal=sorted(lilter((x/x).__ne__,tap(lambda p: denom(p)*p,r)),key=tuple)
        if not(len(p.internal)): p.internal=[polynomial(1),]
    __repr__=lambda p: '*'.join(starmap(lambda f,m: f+(m!=1)*sup(m),rle(map(lambda n: (b:=len(tilter(id,n))!=1)*'('+str(n)+b*')',p))))+(((num:=p.outerFactor.numerator)!=1)*('*'+str(num))+((den:=p.outerFactor.denominator)!=1)*('/'+str(den)))
    __len__=lambda p: len(p.internal)
    __iter__=lambda p: iter(p.internal)
    index=lambda p,f: p.internal.index(f)
    __getitem__=lambda p,i: p.internal[i]
    __call__=lambda p,x: prod(map(rcall(x),p))
    polynomial=lambda p: prod(p,polynomial(1))


rootFormulae=lambda *a,fracMode=True,complalways=False,quadsurd=True: (lambda a,b=0,c=0,d=0,e=0: #complalways will return complexes with +0j's for uniformity irrespective of input complexness
 (lambda wi,wo: (lambda di,do: tuple(chap(lambda i: (lambda ir: map(lambda j: (-1)**i*do/2+(-1)**j*ir/2-b/(4*a),range(2)))(sqrt((b/a)**2/2+(-1)**i*(4*b*c/a**2-8*d/a-(b/a)**3)/(4*do)-di-(wo*a*wi+4*c/a)/3)),range(2))))(wi/(3*cbrt(2)*a),sqrt((b/a)**2/4+di+wo/3*a*wi-2*c/(3*a))))(cbrt((lambda d: sqrt(d**2-4*(12*a*e-3*b*d+c**2)**3)+d)(-72*a*c*e+27*a*d**2+27*b**2*e-9*b*c*d+2*c**3)),cbrt(2)*(12*a*e-3*b*d+c**2))
if e else
 (lambda cb: tap(lambda i: (lambda co: (co/2*cb+co.conjugate()*(3*a*c-b**2)/(2*cb)-b)/(3*a))(sqrt(3)*1j*(-1)**i-1 if i else 2),range(3)))(cbrt((sqrt((9*a*b*c-27*a**2*d-2*b**3)**2+4*(3*a*c-b**2)**3)-27*a**2*d+9*a*b*c-2*b**3)/2))
if d else
 (quadroots(tap(int,(c,b,a))) if quadsurd else (lambda sq: (-(s:=b+sgn((sgn(b)/sgn(sq)).real)*sq)/(2*a),2*c/s) if True else tap(lambda e: ((-1)**e*sq-b)/(2*a),range(2)))((lambda d: sqrt(abs(d))*(1j**(d<0) if complalways else 1j if d<0 else 1))(b**2-4*a*c))) #numerical stability; https://codereview.stackexchange.com/a/294432
if c else
 (-frac(b,a),)
if b else
 ValueError('that is not how degree-0 polynomials work'))(*(funcxp(taph(frac),fracMode))((a[0] if len(a)==1 and type(a[0]) in {polynomial,tuple} else a)[::-1])) #I was going to include an f but this program is too small to contain it
quadroots=lambda p: tap(lambda e: surd([[[-p[1],2*p[2]],1],[[(-1)**e*(p[1]**2-4*p[2]*p[0]),4*p[2]**2],2]]),range(2)) #surd class may only be used for quadroots, I don't think others can generally be unnested radicals
newton=lambda p,x,n=1: funcxp(lambda x: x-p.diff()(x)/p(x),n)(x)
roots=lambda p: tuple(chap(rootFormulae,factorise(p)))

charpoly=characteristic=lambda m: polynomial(chartuple(m))
eigenvals=eigenvalues=lambda m: roots(charpoly(m))
#eigenvectors=lambda m,vals=None: tap(lambda v: (lambda t,tt: (lambda x,y: (lambda q: q[:x]+((1,),)+q[x:])(matmul(inverse(tap(lambda t: t[:x]+t[x+1:],t[:y]+t[y+1:])),tap(lambda t: (-t[x],),t[:y]+t[y+1:]))))(*next(stilter(lambda x,y: all(map(lambda t: t[x] and any(t[:x]+t[x+1:]),t[:y]+t[y+1:])) and all(map(lambda tt: tt[y] and any(tt[:y]+tt[y+1:]),tt[:x]+tt[x+1:])),product(range(len(t)),repeat=2)))))(t:=tarmap(lambda i,r: r[:i]+(r[i]-v,)+r[i+1:],enumerate(m)),tuple(transpose(t))),eigenvalues(m) if vals==None else vals) #this one is really bad and doesn't work on triangulars i think (do not use it)
eigenbasis=lambda m,v: (lambda m: tap(lambda i: mat(tap(lambda r: (-r[i],),m[:i])+((1,),)+((0,),)*(len(m)+~i)),filter(lambda i: not m[i][i],range(len(m)))))(reduceRowEchelon(tarmap(lambda y,r: tarmap(lambda x,a: a-(x==y)*v,enumerate(r)),enumerate(m)),postPivot=True)) #returns the eigenbasis of inputted eigenvalue
eigenvecs=eigenvectors=lambda m,vals=None: tap(lambda v: (v,)+eigenbasis(m,v),sorted(set(eigenvalues(m))) if vals==None else vals)
#if an eigenvector is the start of a chain, use generaliseds to get the rest
concat=lambda a,b: tuple(a)+tuple(b)
generaliseds=lambda m,val,mult,vec=None: tap(expumulate(lambda v: mat(tap(lambda r: (r[-1],),reduceRowEchelon(tap(concat,tarmap(lambda i,r: r[:i]+(r[i]-val,)+r[i+1:],enumerate(m)),v),postPivot=True))),mult-1),tap(lambda v: v[1:],eigenvectors(m,(val,)))[0] if vec==None else vec) #all generalised eigenvectors corresponding with a given eigenvalue and multiplicity #do not put mat(inverse(tarmap(lambda i,r: r[:i]+(r[i]-eig,)+r[i+1:],enumerate(m)))).__mul__ into the expumulate()
'''
>>> print(tap(tuple,generaliseds(mat((1-x)**4),1,4)))
(((1,1,1,1)ᵀ, (3,2,1, )ᵀ, (3,1, , )ᵀ, (1, , , )ᵀ),)
>>> n=3;m=mat(tap(lambda i: tap(lambda j: j==i if j in {0,n} else frac(abs(j-i)==1,2),range(n+1)),range(n+1)));print(stratrix(tap(taph(stratrix),eigenvecs(m))))
(-1/2,(-1,3,-3,1)ᵀ,
  1/2,(1,-1,-1,1)ᵀ,
    1,  (1, , , )ᵀ,( , , ,1)ᵀ)
'''
#eigenvectors=lambda A,eigenvalues: tap(lambda k: tap(lambda i: prod(map(values[i].__sub__,eigenvalues(tap(lambda t: t[:k]+t[k+1:],A[:k]+A[k+1:]))))/prod(map(values[i].__sub__,values[:i]+values[i+1:])),range(len(A))),range(len(A))) #very elegant form from https://terrytao.wordpress.com/2019/08/13/eigenvectors-from-eigenvalues (however only supporting Hermitians)

A076626=lambda n: (1,0,-1,0)[n-k&3]*(choose((n+k>>1)-1,k)+frac(choose((n+k>>1)-2,k-2),4) if 1 else frac(n*(n-2)+k,(n+k-2)*(n+k))*choose(n+k>>1,k))*2**k

A285824help=lambda n,i,p: smp(lambda j: comb(n,*j*(i,),n-i*j)//fact(j)**2*A285824help(n-i*j,i-1,p+j)*x**j,range(n//i+1)) if n and i>1 else fact(n+p)//fact(n)*x**n
A285824internal=lambda n,k,i,p: smp(lambda j: comb(n,*j*(i,),n-i*j)*A285824internal(n-i*j,k-j,i-1,p+j)//fact(j)**2,range(min(n//i,k)+1)) if k and n>=k and i>1 else int(k==n) and fact(n+p)//fact(n)
#A285824internal(n,k,i,p)=A285824internal(n,k,i,0)*(k+p)!/k!
A285824internalk0=lambda n,i,p: (n==0)*fact(p)
A285824internalk1=lambda n,i,p: (n==1 or i>=n>0)*fact(p+1)
A285824internalk2=lambda n,i,p: (n==2 or smp(lambda i:(i>n>>1)*2*comb(n,i)+(~n&1 and i==n>>1)*comb(2*i-1,i),range(i+1)))*fact(p+2)>>1
A285824internalk3=lambda n,i,p: (A285824internalk3(n,i-1,p)+comb(n,i)*(n==2 or smp(lambda j:(j>n-i>>1)*2*comb(n-i,j)+(~n-i&1 and j==n-i>>1)*comb(2*j-1,j),range(i)))+comb(n,i,i)*(n-2*i==1 or i-1>=n-2*i>0)//4+comb(n,i,i,i)*(n==3*i)//36 if n>=3 and i>1 else n==3)*fact(p+3)//6
A285824internalk3=lambda n,i,p: A285824internalk3(n,i-1,p)+comb(n,i)*((n-i==2 or smp(lambda j:(j>n-i>>1)*2*comb(n-i,j)+(~n-i&1 and j==n-i>>1)*comb(2*j-1,j),range(i)))*fact(p+3)>>1)+comb(n,i,i)*(n-2*i==1 or i-1>=n-2*i>0)*fact(p+3)//4+comb(n,i,i,i)*(n-3*i==0)*fact(p+3)//36 if n>=3 and i>1 else (3==n)*fact(n+p)//fact(n)
A285824row=lambda n: A285824help(n,n,0)
A285824=lambda n,k: A285824internal(n,k,n-k+1,0)
#lambda n: int(bool(n)) #col 1
A285917=lambda n: n and (1<<n)-(~n&1 and comb(n,n>>1)>>1)-2 #col 2 #lambda n: A285824internal(n,2,n-1,0)
A285918=lambda n: A285824internalk3(n,n-2,0)
A285918internal=lambda n,i,p=0: A285918internal(n,i-1)+comb(n,i)*A285824internal(n-i*j,k-j,i-1,p+j)//4+comb(n,i,i)*(n-2*i==1 or i-1>=n-2*i>0)*3//2+comb(n,i,i,i)*(n-3*i==0)//6 if n>=3 and i>1 else int(3==n)
A285918=lambda n: A285918internal(n,n-2)


A285824internalk3=lambda n,i,p: A285824internalk3(n,i-1,p)+comb(n,i)*A285824internal(n-i,2,i-1,p+1)+comb(n,i,i)*(n-2*i==1 or i-1>=n-2*i>0)*fact(p+3)//4+comb(n,i,i,i)*(n-3*i==0)*fact(p+3)//36 if n>=3 and i>1 else (3==n)*fact(n+p)//fact(n)
