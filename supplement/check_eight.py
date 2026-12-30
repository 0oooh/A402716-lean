"""Exhaust all order-eight minimizers of OEIS A402716, Python 3.10+.

Run with "python3 check_eight.py". Only the standard library is needed.
A graph is a tuple of open-neighborhood bit masks. Bit i denotes vertex i.

Coverage. Start with the empty graph. For each order n, remove a vertex
of minimum degree from an arbitrary n-vertex graph. The remaining graph,
possibly disconnected, has a representative at order n-1 by induction.
Transporting the removed vertex's neighborhood to that representative
gives one of the masks used below. Requiring minimum degree for the new
vertex therefore preserves every class. No assumption on connectivity
is needed in the generation step. We test connectivity on the results.

For an independent coverage check we sum n!/|Aut(G)| over all classes
and over connected classes, comparing to two labeled graph counts.
"""

from functools import cache
from itertools import permutations, product
from math import comb, factorial


def refine(graph):
    """Ordered color classes invariant under isomorphism."""
    cells = [tuple(range(len(graph)))]
    while True:
        masks = [sum(1 << i for i in cell) for cell in cells]
        refined = []
        for cell in cells:
            if len(cell) == 1:
                refined.append(cell)
                continue
            groups = {}
            for i in cell:
                signature = tuple((graph[i] & mask).bit_count() for mask in masks)
                groups.setdefault(signature, []).append(i)
            refined.extend(tuple(groups[key]) for key in sorted(groups))
        if len(refined) == len(cells):
            return cells
        cells = refined


@cache
def relabel(order):
    """A table mapping any old neighborhood mask to its reordered mask."""
    image = [0] * len(order)
    for new, old in enumerate(order):
        image[old] = 1 << new
    table = [0]
    for bit in image:
        table += [mask | bit for mask in table]
    return bytes(table)  # n <= 8


def canonical(graph):
    """Return an exact canonical adjacency tuple and the automorphism order.

    Every isomorphism preserves the ordered cells since their successive
    signatures are neighbor counts in previously determined cells. Enumerate
    every order within those cells. The least full adjacency tuple is an
    invariant, and equal tuples exhibit an isomorphism. The orders giving a
    fixed least tuple are exactly the images of one order by automorphisms.

    A cell can be kept in just one order if every transposition of its first
    vertex with another is an automorphism. Those transpositions generate
    the full symmetric group of the cell. Restore its factorial multiplicity.
    """
    choices = []
    multiplier = 1
    for cell in refine(graph):
        a = cell[0]
        if all((graph[a] ^ graph[b]) & ~((1 << a) | (1 << b)) == 0 for b in cell):
            choices.append((cell,))
            multiplier *= factorial(len(cell))
        else:
            choices.append(permutations(cell))

    best = None
    count = 0
    for blocks in product(*choices):
        order = sum(blocks, ())
        table = relabel(order)
        code = tuple(table[graph[i]] for i in order)
        if best is None or code < best:
            best, count = code, 1
        elif code == best:
            count += 1
    return best, count * multiplier


def next_order(previous):
    """Extend each representative by all allowed masks, then deduplicate."""
    classes = {}
    for graph in previous:
        top = 1 << len(graph)
        degrees = [row.bit_count() for row in graph]
        for mask in range(top):
            degree = mask.bit_count()
            if any(d + ((mask >> i) & 1) < degree for i, d in enumerate(degrees)):
                continue
            extended = tuple(
                row | top if mask & (1 << i) else row for i, row in enumerate(graph)
            ) + (mask,)
            rep, aut = canonical(extended)
            prior = classes.setdefault(rep, aut)
            assert prior == aut
    return classes


def connected(graph):
    seen = pending = 1
    while pending:
        v = pending & -pending
        new = graph[v.bit_length() - 1] & ~seen
        pending = (pending ^ v) | new
        seen |= new
    return seen == (1 << len(graph)) - 1


def enumerate_graphs():
    classes = {(): 1}
    connected_counts = [0]
    print("n   all classes  connected classes   all labeled  connected labeled")
    for n in range(1, 9):
        classes = next_order(classes)
        connected_classes = {g: a for g, a in classes.items() if connected(g)}
        # In a disconnected labeled graph, choose the k-vertex component
        # containing vertex 0, then put any graph on the other n-k vertices.
        total = 1 << comb(n, 2)
        count = total - sum(
            comb(n - 1, k - 1) * connected_counts[k] * (1 << comb(n - k, 2))
            for k in range(1, n)
        )
        connected_counts.append(count)
        assert all(factorial(n) % a == 0 for a in classes.values())
        assert sum(factorial(n) // a for a in classes.values()) == total
        assert sum(factorial(n) // a for a in connected_classes.values()) == count
        print(f"{n} {len(classes):13} {len(connected_classes):18} {total:13} {count:18}")
    return connected_classes


def edge_product(graph):
    """Compute 1-F_G by multiplying factors in the idempotent quotient.

    Each key is a squarefree monomial. Multiplication of monomials is
    bitwise union. Keep the coefficients signed, including cancellations.
    """
    poly = {0: 1}
    for i, row in enumerate(graph):
        for j in range(i):
            if row & (1 << j):
                edge = (1 << i) | (1 << j)
                for mask, coefficient in list(poly.items()):
                    union = mask | edge
                    poly[union] = poly.get(union, 0) - coefficient
    constant = poly.pop(0)
    assert constant == 1
    return {mask: -c for mask, c in poly.items() if c}


def mobius(graph):
    """Independently invert the Boolean truth table for containing an edge.

    A Boolean evaluation on S is the sum of coefficients indexed by
    subsets of S. Taking differences once per vertex inverts these sums.
    """
    values = [0]
    for neighbors in graph:
        values += [int(bool(hit or (s & neighbors))) for s, hit in enumerate(values)]
    for i in range(len(graph)):
        bit = 1 << i
        for start in range(bit, len(values), bit * 2):
            for s in range(start, start + bit):
                values[s] -= values[s - bit]
    return {mask: c for mask, c in enumerate(values) if c}


# Each pair of digits denotes one edge. All three graphs use vertices 0..7.
EXAMPLES = (
    ("balanced double star", "01 02 03 04 15 16 17", (4, 4, 1, 1, 1, 1, 1, 1)),
    ("mixed branches", "01 02 03 04 15 16 27", (4, 3, 2, 1, 1, 1, 1, 1)),
    ("three subdivided arms", "01 02 03 04 15 26 37", (4, 2, 2, 2, 1, 1, 1, 1)),
)


def main():
    classes = enumerate_graphs()
    scores = {}
    for graph in classes:
        poly = edge_product(graph)
        assert poly == mobius(graph)
        scores[graph] = len(poly)
    minimum = min(scores.values())
    winners = {g for g, score in scores.items() if score == minimum}
    assert minimum == 29 and len(winners) == 3
    labeled = sum(factorial(8) // classes[g] for g in winners)
    print(f"Coefficient checks passed for {len(scores)} connected classes at order 8.")
    print(f"Minimum m(G) = {minimum}, W(G) = {minimum + 1}, classes = {len(winners)}.")
    assert labeled == 17360
    print(f"Found {labeled} labeled minimizers. Edge lists use vertices 0..7.")
    for name, edges, degrees in EXAMPLES:
        rows = [0] * 8
        for edge in edges.split():
            i, j = map(int, edge)
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        rep, aut = canonical(rows)
        assert rep in winners and aut == classes[rep]
        winners.remove(rep)
        assert tuple(sorted((r.bit_count() for r in rep), reverse=True)) == degrees
        poly = edge_product(rows)
        assert poly == mobius(rows) and len(poly) == minimum
        profile = [0] * 9
        for mask in poly:
            profile[mask.bit_count()] += 1
        print(f"  {name}    edges = {edges}")
        print(f"    degrees = {degrees}, |Aut| = {aut}, labeled copies = {factorial(8) // aut}")
        print(f"    terms of 1-F_G at degrees 2..8 = {profile[2:]}")
    assert not winners
    print("All checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the verification checks.")
    main()
