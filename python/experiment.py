"""Run with Python 3.10+ and SymPy: python experiment.py --limit 2000"""
import argparse
import json
import platform
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, log, prod

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


@cache
def factors(n):
    return {int(p): int(k) for p, k in sp.factorint(n).items()}


@cache
def differential(n):
    return {p: (n // p) * k for p, k in factors(n).items()}


def relation(a, b, primes):
    x, y, z = map(differential, (a, b, a+b))
    return [x.get(p, 0) + y.get(p, 0) - z.get(p, 0) for p in primes]


def smith(rows, primes):
    if not rows:
        return {"rank_free": len(primes), "diagonal": []}
    mat = sp.Matrix([relation(a, b, primes) for a, b in rows])
    diag = [abs(int(x)) for x in smith_normal_form(mat, domain=sp.ZZ).diagonal() if x]
    return {"rank_free": len(primes)-len(diag), "diagonal": diag}


def delta(p, x):
    q, remainder = divmod(x - x**p, p)
    assert remainder == 0
    return q


def jet(p, x, depth):
    digits = [x % p]
    for _ in range(depth):
        x = delta(p, x)
        digits.append(x % p)
    return tuple(digits)


def val(p, x):
    assert x != 0
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def local_tests():
    counts = Counter()
    for p in (2, 3, 5, 7):
        for n in range(2, 501):
            if n % p == 0:
                assert val(p, delta(p, n)) == val(p, n)-1
                counts["own_prime"] += 1
                for q in {2, 3, 5, 7} - {p}:
                    assert val(p, delta(q, n)) == val(p, n)
                    counts["other_prime"] += 1
        for depth in (1, 2):
            m = p**(depth+1)
            assert len({jet(p, i, depth) for i in range(m)}) == m
            assert all(jet(p, i+m, depth) == jet(p, i, depth) for i in range(m))
            counts["tested_residue_classes"] += m

    def profile(p, a, b):
        return tuple(jet(p, x, 1) for x in (a, b, a+b))

    local = [{profile(p,a,b) for a,b in product(range(p*p), repeat=2)
              if a % p or b % p} for p in (2,3)]
    observed = {(profile(2,a,b), profile(3,a,b))
                for a,b in product(range(36), repeat=2) if gcd(gcd(a,b),36) == 1}
    assert observed == set(product(*local))
    def mixed_signature(n):
        return [delta(2,delta(3,n)) % 6, delta(3,delta(2,n)) % 6]

    matched_mixed = [mixed_signature(n) for n in (5,16,21)]
    assert matched_mixed == [mixed_signature(n) for n in (5,1024,1029)]
    x = sp.symbols("x")
    d = lambda p, z: (z-z**p)/p
    bracket = sp.factor(d(2,d(3,x))-d(3,d(2,x)))
    bracket_value = sp.lambdify(x, sp.expand(72*bracket), "math", cse=False)
    for n in range(-250, 251):
        assert 72*(delta(2,delta(3,n))-delta(3,delta(2,n))) == bracket_value(n)
    return {"valuations_and_jets": counts, "local_sizes": list(map(len,local)),
            "joint_size":len(observed), "collision_mixed_mod_six":matched_mixed,
            "commutator":str(bracket),
            "commutator_at_2":delta(2,delta(3,2))-delta(3,delta(2,2))}


def filtration_data():
    small = [(1,8), (1,2), (1,1)]
    levels = []
    for bound in (10, 30, 100, 300, 1000):
        # Fixed columns, only S-smooth primitive triples. Height is not used
        # to score a triple. The bound specifies which relations are admitted.
        primes = (2,3,5,7)
        smooth = {n for n in range(1,bound+1) if set(factors(n)) <= set(primes)}
        rows = sorted((a,c-a) for c in smooth for a in smooth
                      if 1 < a <= c-a and c-a in smooth and gcd(a,c)==1)
        levels.append({"bound":bound, "rows":len(rows), **smith(rows,primes)})
    primes = list(sp.primerange(2, 101))
    base = [(2,3),(2,5),(3,4),(3,5),(2,7)]
    matrix = sp.Matrix([relation(a,b,(2,3,5,7)) for a,b in base])
    minors = [int(matrix[indices,:].det()) for indices in ([0,1,2,3],[0,1,3,4])]
    assert gcd(*minors) == 1
    return {"small_chain":[smith(small[:j], (2,3)) for j in (1,2,3)],
            "unit_free_base":base, "base_minors":minors,
            "primitive_without_one":levels,
            "successor_to_100":smith([(1,p-1) for p in primes], primes)}


def certified_norm(b, p):
    # For 1+b=p^k, all nondegenerate solutions have nonzero w_p.
    primes = sorted(factors(b))
    left = [differential(b)[q] for q in primes]
    t = differential(b+1)[p]
    g = gcd(*left)
    lower = g // gcd(g,t)
    # If this lower bound is attained, no smaller primitive or imprimitive
    # nondegenerate solution exists. Sign symmetry allows positive w_p.
    for head in product(range(-lower, lower+1), repeat=len(primes)-1):
        missing = lower*t - sum(x*y for x,y in zip(left, head))
        last, rem = divmod(missing, left[-1])
        if rem == 0 and abs(last) <= lower:
            w = [*head,last,lower]
            assert sum(x*y for x,y in zip(left, w)) == t*w[-1]
            return {"triple":[1,b,b+1], "primes":primes+[p], "norm":lower, "w":w}
    raise ValueError("This lower bound was not attained.")


def scan(limit):
    radicals = [0] + [prod(factors(i)) for i in range(1,limit+1)]
    contents = [0] + [gcd(*differential(i).values()) for i in range(1,limit+1)]
    total = hits = nontrivial = 0
    power_checks = 0
    hit_diag = Counter()
    max_quality = (0,None)
    same_baseline = {}
    # Store only ABC hits for a second pass, keeping memory bounded.
    for c in range(2,limit+1):
        for a in range(1,c//2+1):
            if gcd(a,c)>1:
                continue
            b = c-a
            r = radicals[a]*radicals[b]*radicals[c]
            s = gcd(contents[a],contents[b],contents[c])
            total += 1
            nontrivial += s>1
            if s > 1:
                primes = sorted(factors(a).keys() | factors(b).keys() | factors(c).keys())
                assert gcd(*relation(a,b,primes)) == s
                for ell in factors(s):
                    for n in (a,b,c):
                        if n % ell:
                            assert all(k % ell == 0 for k in factors(n).values())
                            power_checks += 1
            if c > r:
                hits += 1
                hit_diag[s] += 1
                quality = log(c)/log(r)
                if quality > max_quality[0]:
                    max_quality = (quality, [a,b,c,r,s])
                # First-order complete jets at both 2 and 3, plus exact R
                # and the full one-row Smith type (rank determined by R).
                key = (r,s,a%36,b%36)
                same_baseline.setdefault(key,(a,b,c))
    witnesses = []
    for c in range(2,limit+1):
        for a in range(1,c//2+1):
            b = c-a
            if gcd(a,c)>1:
                continue
            r = radicals[a]*radicals[b]*radicals[c]
            s = gcd(contents[a],contents[b],contents[c])
            hit = same_baseline.get((r,s,a%36,b%36))
            if hit and c < r:
                witnesses.append((log(hit[2]/c)/log(r),hit,(a,b,c),r,s))
    return {"limit":limit,"triples":total,"hits_c_gt_rad":hits,"smith_gt_one":nontrivial,
            "hits_by_smith":dict(sorted(hit_diag.items())), "max_quality":max_quality,
            "smith_power_checks":power_checks,
            "matched_pairs_one_hit_per_key":len(witnesses),
            "widest_match":max(witnesses, default=None)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2000)
    args = parser.parse_args()
    result = {"python":platform.python_version(),"sympy":sp.__version__,
              "scan":scan(args.limit), "lattices":filtration_data(), "jets":local_tests(),
              "norm_certificates":[certified_norm(b,p) for b,p in [(8,3),(80,3),(108,109),(2400,7)]]}
    print(json.dumps(result, indent=2))
