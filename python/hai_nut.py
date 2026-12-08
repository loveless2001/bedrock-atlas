"""Thử nghiệm hai nút đảo được. Chạy: python hai_nut.py"""
from itertools import permutations, product
from math import factorial
import json


def compose(a, b):
    """Apply b, then a."""
    return tuple(a[t] for t in b)


def invert(a):
    result = [0]*len(a)
    for i,t in enumerate(a):
        result[t] = i
    return tuple(result)


def orbit_size(moves):
    reached = {0}
    pending = [0]
    while pending:
        x = pending.pop()
        for f in moves:
            if f[x] not in reached:
                pending.append(f[x])
                reached.add(f[x])
    return len(reached)


def census(n):
    moves = list(permutations(range(n)))
    sq = {a:compose(a,a) for a in moves}
    cube = {a:compose(a,sq[a]) for a in moves}
    inv = {a:invert(a) for a in moves}
    expected = {(sq[u],cube[u]):u for u in moves}
    passing = {}
    transitive = 0
    for a,b in product(moves, repeat=2):
        if cube[a] != sq[b] or compose(a,b) != compose(b,a):
            continue
        u = compose(b,inv[a])
        passing[a,b] = u
        assert sq[u] == a and cube[u] == b
        assert orbit_size([a,b]) == orbit_size([u])
        transitive += orbit_size([u]) == n
    assert passing == expected
    assert len(passing)==factorial(n) and transitive==factorial(n-1)
    return {"states":n,"pairs_examined":len(moves)**2,
            "passing":len(passing),"transitive":transitive}


def bounded_routes(r):
    endpoints = {0}
    for _ in range(r):
        endpoints |= {x+t for x in endpoints for t in (-3,-2,2,3)}
    # Comparing the endpoints of all words of length <= r, with a fixed start.
    for modulus in (6*r+1, 6*r+2, 10*r+7):
        assert len({x % modulus for x in endpoints}) == len(endpoints)
    return len(endpoints)


if __name__ == "__main__":
    results = [census(n) for n in range(1,7)]
    print(json.dumps({"permutations":results, "routes_radius_10":{
          "distinct_endpoints":bounded_routes(10), "sample_ring":61}},
          indent=2))
