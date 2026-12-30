"""Exact integer verification of the exchangeable family and the full contrast."""
from math import comb, lcm


for n in range(2,101):
    # Multiply the paper weights by n-1 to avoid fractions.
    extra = (n+1)*(2**n-2*n)
    total = (n-1)*(n+1)*2**n+extra
    worlds = []
    for sign in (-1,1):
        w = [(n-1)*(n+1+sign*(-1)**k*(n-2*k)) for k in range(n+1)]
        w[0] += extra
        assert min(w)>0 and sum(comb(n,k)*w[k] for k in range(n+1))==total
        assert n*(w[0]+w[1])==total+sign*2*n*(n-1)
        worlds.append(w)
        # Rank each labelled outcome for a focal manager with n-1 portable rivals.
        if n<=12:
            scale = lcm(*range(1,n+1))
            stay = leave = 0
            for x in range(1<<n):
                k = x.bit_count()
                stay += w[k]*(scale//(k or n))*(k==0 or x&1)
                leave += w[k]*scale*(x<2)
            assert stay*n==total*scale
            assert (stay<leave)==(sign==1)
    for k in range(n-1):
        a,b = [w[k]+2*w[k+1]+w[k+2] for w in worlds]
        assert a==b
print('99 group sizes with matched marginals and threshold crossings, direct payoff enumeration for n=2 through 12')

count = 0
for n in range(1,9):
    scale = lcm(*range(1,n+1))
    for plan in range(1<<n):
        contrast = [0]*n
        for x in range(1<<n):
            ranks = [((x>>i&1)*2 if plan>>i&1 else 1) for i in range(n)]
            high = max(ranks)
            prize = scale//ranks.count(high)
            for i,r in enumerate(ranks):
                if r==high:
                    contrast[i] += (-1)**x.bit_count()*prize
        assert not any(contrast)
        count += n
print(count,'manager/profile contrasts')
