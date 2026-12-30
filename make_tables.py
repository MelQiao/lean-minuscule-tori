"""Generate literal Lean data by reflecting scaled coordinates, independently of the audit."""
from collections import deque


def vec(xs):
    return "#v[" + ", ".join(map(str, xs)) + "].get"


def emit(name, k, start, adjacent, rotation):
    r = len(start)
    indices = range(r)

    def label(x, i):
        a = 2*x[i] - sum(x[j] for j in adjacent[i])
        assert a % k == 0
        return a // k

    def reflect(x, i):
        y = list(x)
        y[i] -= k * label(x, i)
        return tuple(y)

    def rotate(x):
        return tuple(x[rotation.index(i)] for i in indices)

    # Number the vertices so each noninitial vertex has a smaller neighbour.
    pending = deque([start])
    number = {}
    while pending:
        x = pending.popleft()
        if x in number:
            continue
        number[x] = len(number)
        pending.append(tuple(x[i] for i in rotation))
        pending.extend(reflect(x, i) for i in indices)
    weights = list(number)
    n = len(weights)
    base = [next(j for j, x in enumerate(weights) if label(x, i) == 1) for i in indices]
    total = list(start)
    x = rotate(start)
    while x != start:
        total = [a+b for a, b in zip(total, x)]
        x = rotate(x)
    assert all(a % k == 0 for a in total)
    rows = [vec(number[reflect(x, i)] for x in weights) for i in indices]
    print(f"namespace {name.upper()}\n")
    print(f"def weights : Fin {n} → Fin {r} → ℤ :=\n  #v[")
    print(",\n".join("    " + vec(x) for x in weights) + "].get\n")
    print(f"def reflections : Fin {r} → Fin {n} → Fin {n} :=\n  #v[")
    print(",\n".join("    " + row for row in rows) + "].get\n")
    print(f"def cycle : Fin {n} → Fin {n} :=\n  " + vec(number[rotate(x)] for x in weights))
    print(f"\ndef pairing (x : Fin {n}) : Fin {r} → ℤ :=")
    print("  let w := weights x")
    print("  " + vec(f"(2 * w {i}" + "".join(f" - w {j}" for j in adjacent[i]) +
                     f") / {k}" for i in indices))
    print(f"""
def table : Table {n} {r} {k} where
  wt := weights
  s := reflections
  base := {vec(base)}
  d := cycle
  perm := {vec(rotation)}
  label := pairing
  adj := {vec(list(xs) for xs in adjacent)}
  cartan := by decide +kernel
  nonzero := by decide
  descent := by decide +kernel
  conjugate := by decide +kernel
  diagram := by decide +kernel
  onto := by decide +kernel
  basis := by decide +kernel
  step := by decide +kernel
  bounds := by decide +kernel
  nontrivial := by decide +kernel
  distinct := by decide +kernel
""")
    if name == "D4":
        print("def swap : Fin 24 → Fin 24 := " + vec(number[(a,b,d,c)] for a,b,c,d in weights))
    print(f"-- The orbit sum divided by {k} is " + vec(a//k for a in total))
    print(f"end {name.upper()}\n")


if __name__ == "__main__":
    emit("D4", 2, (2, 2, 1, 1), [(1,), (0, 2, 3), (1,), (1,)], [2, 1, 3, 0])
    emit("E6", 3, (4, 3, 5, 6, 4, 2), [(2,), (3,), (0, 3), (1, 2, 4), (3, 5), (4,)],
         [5, 1, 4, 3, 2, 0])
