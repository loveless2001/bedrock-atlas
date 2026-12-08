"""Classify connected positive sum/product networks with a known positive reading.

Run: python sum_product_networks.py
Each edge (i,j,kind) uses the sum or product of baseline readings i and j
as its measured constant. An independent path-matrix solver checks the census.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
import json


def neighbours(n, edges):
    adjacency = [[] for _ in range(n)]
    for i,j,kind in edges:
        adjacency[i].append((j,kind))
        adjacency[j].append((i,kind))
    return adjacency


def check(values, base, edges):
    return all(x > 0 for x in values) and all(
        (values[i]+values[j] == base[i]+base[j] if kind == "sum"
         else values[i]*values[j] == base[i]*base[j]) for i,j,kind in edges)


def reciprocal_solver(base, edges):
    """Write 1/(value_i-base_i) as slope_i*t + offset_i when it exists."""
    adj = neighbours(len(base), edges)
    forms = {0:(Q(1),Q(0))}
    queue = deque([0])
    forced = set()
    conflict = False
    while queue:
        i = queue.popleft()
        a,b = forms[i]
        for j,kind in adj[i]:
            if kind == "sum":
                c,d = -a,-b
            else:
                c,d = -base[i]*a/base[j], (-1-base[i]*b)/base[j]
            if j not in forms:
                forms[j] = c,d
                queue.append(j)
                continue
            e,f = forms[j]
            if c != e:
                forced.add((f-d)/(c-e))
            elif f != d:
                conflict = True
    if len(forms) < len(base):
        return "disconnected", None
    if conflict or len(forced)>1:
        return "one", None
    if not forced:
        return "continuum", None
    t, = forced
    z = [forms[i][0]*t+forms[i][1] for i in range(len(base))]
    if 0 in z:
        return "one", None
    candidate = tuple(p+1/y for p,y in zip(base,z))
    if not all(x>0 for x in candidate):
        return "one", None
    assert check(candidate,base,edges)
    return "two", candidate


def projective_solver(base, edges):
    """Independently propagate readings themselves by fractional linear maps."""
    adj = neighbours(len(base),edges)
    matrices = {0:(1,0,0,1)}
    queue = deque([0])
    candidates = None
    while queue:
        i = queue.popleft()
        a,b,c,d = matrices[i]
        for j,kind in adj[i]:
            if kind == "sum":
                s = base[i]+base[j]
                new = (s*c-a,s*d-b,c,d)
            else:
                p = base[i]*base[j]
                new = (p*c,p*d,a,b)
            if j not in matrices:
                matrices[j] = new
                queue.append(j)
                continue
            A,B,C,D = new
            E,F,G,H = matrices[j]
            outer = A*G-E*C
            middle = A*H+B*G-E*D-F*C
            constant = B*H-F*D
            if (outer,middle,constant) == (0,0,0):
                continue
            root = base[0]
            assert outer*root**2+middle*root+constant==0
            roots = {Q(root)}
            if outer:
                roots.add(-Q(middle,outer)-root)
            candidates = roots if candidates is None else candidates & roots
    if len(matrices) < len(base):
        return "disconnected", None
    if candidates is None:
        return "continuum", None
    for r in candidates - {base[0]}:
        values = []
        for i in range(len(base)):
            a,b,c,d = matrices[i]
            if c*r+d == 0:
                break
            values.append((a*r+b)/(c*r+d))
        if len(values)==len(base) and check(values,base,edges):
            return "two", tuple(values)
    return "one", None


def census(base):
    pairs = list(combinations(range(len(base)),2))
    counts = Counter()
    for masks in product(range(4),repeat=len(pairs)):
        edges = [(i,j,k) for (i,j),mask in zip(pairs,masks)
                 for bit,k in ((1,"sum"),(2,"product")) if bit & mask]
        first = reciprocal_solver(base,edges)
        assert first == projective_solver(base,edges)
        counts[first[0]] += 1
    return counts


def three_knob_link():
    # The constants use only fixed readings of 2 and 3. Quadratics with
    # known sum and product give the complete ordered pairs in each block.
    # The extra prime 23 links the two blocks by the primitive sum 10+13=23.
    first = [(u,12-u) for u in range(1,12) if u*(12-u)==35]
    second = [(u,24-u) for u in range(1,24) if u*(24-u)==143]
    solutions = [(a,b,c,d,2*a+d) for a,b in first for c,d in second]
    assert len(solutions)==4
    assert all(a+b==12 and 1+a*b==36 and c+d==24 and 1+c*d==144 and 2*a+d==e
               for a,b,c,d,e in solutions)
    return solutions


if __name__ == "__main__":
    base = (5,7,11,13)
    edges = [(0,1,"sum"),(1,2,"product"),(2,3,"sum"),(3,0,"product")]
    status, alt = reciprocal_solver(base,edges)
    assert (status,alt) == ("two",(Q(13,2),Q(11,2),Q(14),Q(10)))
    # On this arithmetic realization, 2 and 3 are already fixed by 1+1 and 1+2.
    u,v,w,z = alt
    assert u+v==12 and 4+v*w==81 and w+z==24 and 1+64==z*u
    print(json.dumps({"base":base,"four_cycle_other":list(map(str,alt)),
                      "all_four_vertex_networks":census(base),
                      "three_knob_link_order_5_7_11_13_23":three_knob_link()},indent=2))
