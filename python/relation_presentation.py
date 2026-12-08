"""Integral Smith tests for the presentations of addition defects.

Run: python relation_presentation.py
All modes impose symmetry by choosing the unordered pair as generator.
"""
import argparse
import json
from functools import cache
from math import gcd

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


@cache
def d(n, p):
    return (n // p) * int(sp.factorint(n).get(p, 0))


def fermat_bridge(bound=200):
    primes = list(sp.primerange(2,bound+1))
    cases = 0
    obstructions = []
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        def delta(x):
            return (x-x**p)//p

        weights = {q:delta(q) % p for q in primes}
        projected = [0] + [sum(d(n,q)*weights[q] for q in sp.factorint(n)) % p
                            for n in range(1,bound+1)]
        assert all(projected[n] == delta(n) % p for n in range(1,bound+1))
        for n in range(2,bound+1):
            for a in range(1,n//2+1):
                b = n-a
                assert (projected[a]+projected[b]-projected[n]) % p == (
                    (n**p-a**p-b**p)//p) % p
                cases += 1
        error = delta(p*p)-2*p*delta(p)
        assert error == -p*delta(p)**2 and error % (p*p) == p*p-p
        obstructions.append([p, error % (p*p)])
    return {"sum_bound":bound, "defect_tests":cases, "product_error_mod_p_squared":obstructions}


def polynomial_specializations(bound=200):
    t, x, y = sp.symbols("t X2 X3")
    example = sp.cancel((12-(2-t*x)**2*(3-t*y))/t)
    assert sp.expand(example - (12*x+4*y-t*(3*x*x+4*x*y)+t*t*x*x*y)) == 0
    # Evaluate by unfolding the twisted product on prime factors.
    cases = 0
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        for n in range(1,bound+1):
            value = 0
            partial = 1
            for q,k in sp.factorint(n).items():
                weight = (q-q**p)//p
                for _ in range(k):
                    value = partial*weight + q*value - p*weight*value
                    partial *= q
            assert partial == n and value == (n-n**p)//p
            cases += 1
    return {"n12":str(sp.collect(example,t)), "exact_jet_specializations":cases}


def smith(rows, columns):
    """Remove integral unit pivots before computing the remaining Smith factors."""
    active = [{j:v for j,v in row.items() if v} for row in rows]
    active = [row for row in active if row]
    pivots = 0
    while active:
        choices = ((len(row), index, key) for index, row in enumerate(active)
                   for key, coeff in row.items() if abs(coeff) == 1)
        choice = min(choices, default=None)
        if choice is None:
            break
        _, index, col = choice
        pivot = active.pop(index)
        lead = pivot[col]
        for row in active:
            scale = row.get(col, 0)*lead
            if scale:
                for j, value in pivot.items():
                    updated = row.get(j, 0) - scale*value
                    if updated:
                        row[j] = updated
                    else:
                        row.pop(j, None)
        active = [row for row in active if row]
        pivots += 1
    rest = []
    if active:
        keys = sorted(set().union(*(row.keys() for row in active)))
        matrix = sp.Matrix([[row.get(k, 0) for k in keys] for row in active])
        rest = [abs(int(v)) for v in smith_normal_form(matrix, domain=sp.ZZ).diagonal() if v]
    return {"free":columns-pivots-len(rest), "unit_factors":pivots+rest.count(1),
            "torsion":[v for v in rest if v != 1]}


def presentation(bound, mode):
    generators = [(a,n-a) for n in range(2,bound+1) for a in range(1,n//2+1)
                  if mode == "full" or gcd(a,n)==1]
    indices = {pair:j for j,pair in enumerate(generators)}
    primes = list(sp.primerange(2,bound+1))
    values = [[d(a,p)+d(b,p)-d(a+b,p) for p in primes] for a,b in generators]
    # Independently verify the image lattice, including its integral index.
    image = smith([dict(enumerate(row)) for row in values], len(primes))
    assert image["free"] == 0 and not image["torsion"]
    relations = set()

    def insert(terms):
        row = {}
        for a,b,coeff in terms:
            g = gcd(a,b)
            if g != 1 and mode == "internal":
                return
            if mode == "reduced":
                a,b,coeff = a//g, b//g, g*coeff
            key = indices[tuple(sorted((a,b)))]
            row[key] = row.get(key,0) + coeff
        sparse = sorted((j,v) for j,v in row.items() if v)
        if sparse:
            if sparse[0][1] < 0:
                sparse = [(j,-v) for j,v in sparse]
            relations.add(tuple(sparse))

    for n in range(3,bound+1):
        for a in range(1,n-1):
            for b in range(1,n-a):
                c = n-a-b
                insert([(a,b,1),(a+b,c,1),(b,c,-1),(a,b+c,-1)])
    if mode == "full":
        for a,b in generators:
            for k in range(2,bound//(a+b)+1):
                insert([(k*a,k*b,1),(a,b,-k)])
    for row in relations:
        assert all(sum(coeff*values[j][i] for j,coeff in row) == 0
                   for i in range(len(primes)))
    group = smith([dict(row) for row in sorted(relations)], len(generators))
    if mode != "internal":
        assert group["free"] == len(primes) and not group["torsion"]
    return {"generators":len(generators), "nonzero_distinct_rules":len(relations),
            **group, "excess_rank_over_image":group["free"]-len(primes)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bounds", nargs="*", type=int, default=[3,4,6,8,10,12,16,20])
    args = parser.parse_args()
    data = {n:{mode:presentation(n,mode) for mode in ("full","reduced","internal")}
            for n in args.bounds}
    print(json.dumps({"sympy":sp.__version__, "cutoffs":data, "fermat_bridge":fermat_bridge(),
                      "polynomial":polynomial_specializations()},
                     indent=2))
