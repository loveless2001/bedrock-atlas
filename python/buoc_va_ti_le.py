"""Hai phép thử hữu hạn. Chạy bằng Python 3, không cần cài thư viện."""
from itertools import product
from math import gcd


def cyclic_maps(n):
    """Count all maps of a cycle that send each step to the same increment."""
    counts = [0] * n
    for f in product(range(n), repeat=n):
        increment = (f[1] - f[0]) % n
        if all((f[(i+1) % n] - f[i]) % n == increment for i in range(n)):
            assert all(f[i] == (f[0] + increment*i) % n for i in range(n))
            counts[increment] += 1
    assert counts == [n] * n
    return counts


def build(root, steps):
    x = y = root
    for step in steps:
        if step == "L":
            y += x
        else:
            assert step == "R"
            x += y
    return x, y


def decompose(x, y):
    assert x > 0 and y > 0
    reverse_steps = []
    while x != y:
        if x < y:
            y -= x
            reverse_steps.append("L")
        else:
            x -= y
            reverse_steps.append("R")
    return x, "".join(reversed(reverse_steps))


if __name__ == "__main__":
    for n in range(2, 7):
        counts = cyclic_maps(n)
        print("cycle", n, "maps tested", n**n, "constant-step maps", sum(counts))
    for x,y in product(range(1,201), repeat=2):
        root, word = decompose(x,y)
        assert root == gcd(x,y) and build(root,word) == (x,y)
        assert decompose(3*x,3*y) == (3*root,word)
    print("verified 40000 pairs and their triples in scale")
    for word in ("LLR","LRL"):
        x,y = build(1,word)
        print(word, (x,y), "sum", x+y)
