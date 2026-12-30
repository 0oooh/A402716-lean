"""Classify all minimizers of OEIS A402716 up to order eight (Python 3.10+).

Each graph is a tuple of neighborhood masks. Vertex i corresponds to bit i.
Deleting any leaf of a spanning tree leaves a connected graph. Reversing
this step with every nonempty neighborhood generates all connected graphs.
"""

from itertools import permutations, product
from math import isqrt


def extend(graph, neighbors):
    """Add one vertex whose neighbors form a nonempty subset of the old graph."""
    top = 1 << len(graph)
    return tuple(
        mask | (top if neighbors >> i & 1 else 0)
        for i, mask in enumerate(graph)
    ) + (neighbors,)


def canonical(graph):
    """Choose the least encoding among all orders of nonincreasing degree."""
    groups = {}
    for i, mask in enumerate(graph):
        groups.setdefault(mask.bit_count(), []).append(i)
    blocks = [permutations(groups[d]) for d in sorted(groups, reverse=True)]

    def encode(order):
        return tuple(
            sum(((graph[i] >> j) & 1) << k for k, j in enumerate(order))
            for i in order
        )

    return min(encode(sum(parts, ())) for parts in product(*blocks))


def terms(graph):
    """Count nonconstant supports via Shih's signed independent-set formula."""
    weights = [1]
    for neighbors in graph:
        # An independent set either omits the new vertex or contains it,
        # in which case it avoids all its neighbors and changes the sign.
        weights += [w - weights[s & ~neighbors] for s, w in enumerate(weights)]
    return sum(w != 0 for w in weights) - 1


def clique(n):
    k = isqrt(n)
    graph = tuple((1 << k) - 1 - (1 << i) for i in range(k))
    for j in range(n - k):
        graph = extend(graph, 1 << (j % k))
    return canonical(graph)


def spider(j, k):
    graph = (0,)
    for _ in range(j):
        graph = extend(graph, 1)
    for _ in range(k):
        graph = extend(graph, 1)
        graph = extend(graph, 1 << (len(graph) - 1))
    return canonical(graph)


def path_with_leaves(a, b, c):
    graph = (2, 5, 2)
    for i, count in enumerate((a, b, c)):
        for _ in range(count):
            graph = extend(graph, 1 << i)
    return canonical(graph)


def run():
    extra = {
        5: {spider(0, 2)},
        6: {spider(1, 2)},
        7: {spider(0, 3), spider(2, 2), path_with_leaves(1, 1, 2)},
        8: {spider(1, 3), path_with_leaves(1, 2, 2)},
    }
    graphs = {(0,)}
    print("order  minimum  minimizing classes")
    for n in range(1, 9):
        candidates = graphs
        if n > 1:
            candidates = (extend(g, b) for g in graphs for b in range(1, 1 << (n - 1)))
            if n < 8:
                # At the final order, only the minimizers need canonical labels.
                graphs = {canonical(g) for g in candidates}
                candidates = graphs
        best = 1 << n
        minimizers = set()
        for g in candidates:
            w = terms(g)
            if w < best:
                best = w
                minimizers.clear()
            if w == best:
                minimizers.add(canonical(g))
        assert best == [0, 1, 3, 5, 9, 13, 21, 29][n - 1]
        assert minimizers == {clique(n)} | extra.get(n, set())
        print(f"{n:>5}  {best:>7}  {len(minimizers):>18}")


if __name__ == "__main__":
    run()
