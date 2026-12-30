"""Finite consistency checks for the proposed second distinct value in gap.tex.

No external packages are needed. The graph checks enumerate vertex subsets
of selected constructions. They do not enumerate all connected graphs.
"""
from math import isqrt


def f(n, k):
    q, b = divmod(n-k, k)
    return (2**k-k-1) + 2**(k-1)*((k+b)*2**q-k)


def gap(n):
    r = isqrt(n)
    q, b = divmod(n-r, r)
    local = 2**(r+q-2) if b < r-1 else 2**(r-2)*(2**(q+1)-1)
    return min(f(n,r-1)-f(n,r), f(n,r+1)-f(n,r), local)


def graph(n, r, edit=None):
    """Clique and private leaves. Optionally move a leaf or give it a second neighbor."""
    q,b = divmod(n-r, r)
    sizes = [q+(i<b) for i in range(r)]
    if edit == 'move':
        assert b <= r-2
        sizes[-2] += 1
        sizes[-1] -= 1
    centers = (1<<r)-1
    rows = [centers ^ (1<<i) for i in range(r)]
    for x,count in enumerate(sizes):
        for j in range(count):
            u = len(rows)
            rows.append(1<<x)
            rows[x] |= 1<<u
            if edit == 'share' and x == j == 0:
                assert b > 0
                rows[u] |= 1<<(r-1)
                rows[r-1] |= 1<<u
    assert len(rows) == n
    return rows


def support(rows):
    # Evaluate the signed independent-set sum on every subset of vertices.
    values = [1]
    for neighbors in rows:
        values += [w-values[s & ~neighbors] for s,w in enumerate(values)]
    return len(values)-1-values.count(0)


def main():
    assert __debug__
    direct = 0
    for n in range(16, 23):
        d = isqrt(n)
        q,b = divmod(n-d,d)
        candidates = []
        for k in (d-1,d,d+1):
            got = support(graph(n,k))
            direct += 1
            assert got == f(n,k)
            if k != d:
                candidates.append(got)
        if b < d-1:
            got = support(graph(n,d,'move'))
            assert got-f(n,d) == 2**(d+q-2)
            candidates.append(got)
            direct += 1
        if b > 0:
            got = support(graph(n,d,'share'))
            assert got-f(n,d) == 2**(d-2)*(2**(q+1)-1)
            candidates.append(got)
            direct += 1
        assert min(candidates)-f(n,d) == gap(n)
        print(f'n={n} minimum={f(n,d)} next candidate={min(candidates)} gap={gap(n)}')
    for n in range(16, 50001):
        d = isqrt(n)
        u = n - d*d
        if u <= d-2:
            want = (d-1)*2**(d-2)+1
        elif u == d-1:
            want = 2**(2*d-2)-2**(d-2)
        elif u <= 2*d-2:
            want = 2**(2*d-2)
        else:
            want = 2**(2*d-1)-d*2**(d-1)-1
        # Also test b=d-1 at u=2d-1, where the upper adjacent size wins.
        assert gap(n) == want, n
    for q in range(3,41):
        for t in range(1,90):
            for z in range(2,90):
                slack2 = 2*((2**z-1)*2**t+1)-(2+2*z-2*q+t)*2**q
                assert slack2 >= 2**q-2
    assignments = 0
    for d in range(4,51):
        for n in range(d*d,(d+1)**2):
            q = (n-d)//d
            for t in range(1, (n-3*d)//2+1):
                w,b = divmod(n-2*d-2*t,d)
                L = 2**(d+t)*(2-d+(d+b)*2**w)-2
                assert L-(f(n,d)+1) >= 2**(d-1)*(d-2)*(2**q-3)+d-2
                assignments += 1
    print(direct, 'support counts,', assignments, 'missed-pair bounds. All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for this checker.')
    main()
