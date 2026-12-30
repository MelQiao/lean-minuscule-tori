"""Exact finite checks for Liu, Lemma 19.12. See RootData.md for conventions."""

from ast import literal_eval
from itertools import permutations, product
from pathlib import Path


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * a * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]) if a)


def closure(seeds, rank, reflect):
    seen = set(seeds)
    pending = list(seen)
    while pending:
        x = pending.pop()
        for i in range(rank):
            y = reflect(x, i)
            if y not in seen:
                seen.add(y)
                pending.append(y)
    return seen


def check(name, rank, edges, nodes, root_count, orbit_size, modulus, characters):
    indices = range(rank)
    basis = [tuple(int(j == i) for j in indices) for i in indices]
    cartan = [[2 * int(i == j) for j in indices] for i in indices]
    for i, j in edges:
        cartan[i-1][j-1] = cartan[j-1][i-1] = -1

    # Root coordinates in the simple basis, weights in the fundamental basis.
    def reflect_root(c, i):
        y = list(c)
        y[i] -= dot(cartan[i], c)
        return tuple(y)

    def reflect_weight(x, i):
        return tuple(a - x[i] * b for a, b in zip(x, cartan[i]))

    roots = closure(basis, rank, reflect_root)
    assert len(roots) == root_count
    weights = {x for x in product((-1, 0, 1), repeat=rank)
               if any(x) and all(abs(dot(c, x)) <= 1 for c in roots)}
    assert {tuple(-a for a in x) for x in weights} == weights
    for c in roots:
        assert any(dot(c, x) == 1 for x in weights)
        assert any(abs(dot(row, c)) == 1 for row in cartan)

    # Compare the actual Lean tables with the independent enumeration above.
    block = Path(__file__).with_name("Instances.lean").read_text().split(
        f"namespace {name}\n", 1)[1].split(f"end {name}", 1)[0]

    def literal(field):
        raw = block.split(f"def {field} :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        return literal_eval(raw.split("--", 1)[0].replace("#v", "").replace(".get", "").strip())

    def fundamental(w):
        values = [dot(col, w) for col in cartan]
        assert all(x % modulus == 0 for x in values)
        return tuple(x // modulus for x in values)

    table = list(map(fundamental, literal("weights")))
    assert len(table) == len(weights) and set(table) == weights
    simple = literal("reflections")
    for i in indices:
        assert [table[j] for j in simple[i]] == [reflect_weight(x, i) for x in table]
    cycle = literal("cycle")
    diagram = [5, 1, 4, 3, 2, 0] if name == "E6" else [3, 1, 0, 2]
    assert [table[j] for j in cycle] == [tuple(x[i] for i in diagram) for x in table]
    if name == "D4":
        assert [table[j] for j in literal("swap")] == [(a, b, d, c) for a, b, c, d in table]

    # Step 2: all six possible nonzero pairing patterns occur for every A2 pair.
    patterns = {(a, b) for a, b in product((-1, 0, 1), repeat=2)
                if (a or b) and abs(a + b) <= 1}
    for c, d in product(roots, repeat=2):
        if tuple(a + b for a, b in zip(c, d)) in roots:
            assert {(dot(c, x), dot(d, x)) for x in weights} - {(0, 0)} == patterns

    reps = [basis[node-1] for node in nodes]
    assert {x for x in weights if min(x) >= 0} == set(reps)
    orbits = [closure([x], rank, reflect_weight) for x in reps]
    assert set.union(*orbits) == weights
    assert all(len(orbit) == orbit_size for orbit in orbits)
    assert len(weights) == orbit_size * len(reps)
    assert all(not any(map(sum, zip(*orbit))) for orbit in orbits)

    # Identify X/X0 by characters, using the index to prove equality of kernels.
    def residue(x):
        return tuple(dot(v, x) % modulus for v in characters)

    zero = (0,) * len(characters)
    index = abs(determinant(cartan))
    assert index == modulus**len(characters)
    assert all(residue(row) == zero for row in cartan)
    classes = [residue(x) for x in reps]
    assert set(classes) == set(product(range(modulus), repeat=len(characters))) - {zero}
    assert all({residue(x) for x in orbit} == {r} for orbit, r in zip(orbits, classes))
    assert residue(tuple(map(sum, zip(*reps)))) == zero
    for d in product(range(modulus), repeat=len(reps)):
        total = tuple(dot(d, column) for column in zip(*reps))
        assert (residue(total) == zero) == (len(set(d)) == 1)

    # Enumerate every diagram symmetry. The induced permutations include the
    # forward cycle in the displayed order of the orbit representatives.
    actions = set()
    for p in permutations(indices):
        if any(cartan[p[i]][p[j]] != cartan[i][j] for i in indices for j in indices):
            continue
        action = tuple(reps.index(basis[p[node-1]]) for node in nodes)
        inverse = [p.index(i) for i in indices]
        for i, orbit in enumerate(orbits):
            assert {tuple(x[j] for j in inverse) for x in orbit} == orbits[action[i]]
        assert action not in actions
        actions.add(action)
    assert actions == set(permutations(range(len(reps))))
    print(f"{name}: roots={len(roots)}, weights={len(weights)}, "
          f"orbits={[len(o) for o in orbits]}, index={index}, "
          f"classes={classes}, diagram actions={len(actions)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions. Run Python without -O or -OO.")
    check("E6", 6, [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)], [1, 6],
          72, 27, 3, [(1, 0, -1, 0, 1, -1)])
    check("D4", 4, [(1, 2), (2, 3), (2, 4)], [1, 3, 4],
          24, 8, 2, [(1, 0, 0, 1), (0, 0, 1, 1)])
