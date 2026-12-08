"""Run with Python 3.10+ and SymPy: python positive_branches.py"""
import json
from itertools import combinations, product
from math import gcd

import sympy as s
from sympy.matrices.normalforms import smith_normal_form


def find_integer_twins():
    # Knob 2 fixed by 1+1=2. Build *all* primitive relations with support
    # contained in {2,3,5} and with sum <=16. Then scan integer knobs >=2.
    u,v = s.symbols("u v")
    readings = {}
    for n in range(1,17):
        fac = s.factorint(n)
        if set(fac) <= {2,3,5}:
            readings[n] = 2**fac.get(2,0)*u**fac.get(3,0)*v**fac.get(5,0)
    rules = {(a,b,a+b): readings[a]+readings[b]-readings[a+b]
             for a,b in combinations(sorted(readings),2)
             if a+b in readings and gcd(a,b)==1}
    twins = []
    full_rank = 0
    for (ra,fa),(rb,fb) in combinations(rules.items(),2):
        jac = s.Matrix([fa,fb]).jacobian([u,v])
        if jac.det().subs({u:3,v:5}) == 0:
            continue
        full_rank += 1
        eval_pair = s.lambdify((u,v),(fa,fb),"math")
        matches = [(x,y) for x,y in product(range(2,13),repeat=2)
                   if (x,y)!=(3,5) and eval_pair(x,y)==(0,0)]
        if matches:
            twins.append({"relations":[ra,rb],"other_integer_pairs":matches})
    return {"relations_after_fixing_two":len(rules), "pairs":len(list(combinations(rules,2))),
            "full_rank_at_standard_reading":full_rank, "finite_box_matches":twins}


def f(x):
    return (x-3)*(x-5)


def lift(system,p,k):
    m = p**k
    polynomials = [(f, lambda x:2*x-8)]
    if system == "B":
        polynomials.append((lambda x:2*(x-3), lambda x:2))
    def root(x,modulus):
        return all(g(x)%modulus==0 for g,_ in polynomials)
    parents = [x for x in range(m) if root(x,m)]
    predicted = {x:[x+m*t for t in range(p)
                    if all((g(x)//m+dg(x)*t)%p==0 for g,dg in polynomials)]
                 for x in parents}
    direct = [x for x in range(p*m) if root(x,p*m)]
    assert sorted(v for children in predicted.values() for v in children) == direct
    return predicted


def main():
    x,u,v = s.symbols("x u v")
    common = [2-x,u+v-x**3,1+u*v-x**4]
    augmented = common+[x+u-v]
    jac_a,jac_b = [s.Matrix(r).jacobian((x,u,v)).subs({x:2,u:3,v:5})
                   for r in (common,augmented)]
    assert jac_b.row(3) == 15*jac_a.row(0)-4*jac_a.row(1)+jac_a.row(2)
    diag = [abs(int(d)) for d in smith_normal_form(jac_a,domain=s.ZZ).diagonal()]
    assert diag == [abs(int(d)) for d in smith_normal_form(jac_b,domain=s.ZZ).diagonal()]
    t = s.symbols("t")
    specialization = {x:2,u:3+t,v:5-t}
    assert s.expand(common[2].subs(specialization)) == 2*t-t**2
    assert s.expand(augmented[3].subs(specialization)) == 2*t
    lift_count = 0
    for system,p,k in product(("A","B"),(2,3,5,7),range(1,5)):
        lift(system,p,k)
        lift_count += 1
    # Independently test the nonsymmetric example with fixed 2 and 3:
    # 5+7=12, 2+243=245; u is the reading of 7 and 12-u that of 5.
    poly = u**2*(12-u)-245
    assert s.expand(poly+(u-7)*(u**2-5*u-35))==0
    other = (5+s.sqrt(165))/2
    assert s.simplify(poly.subs(u,other))==0 and 1<other<11
    print(json.dumps({"search":find_integer_twins(), "smith":diag,
                      "jacobian_A":jac_a.tolist(), "extra_row":list(jac_b.row(3)),
                      "lift_tests":lift_count, "8_to_16":{
                          group:lift(group,2,3) for group in ("A","B")},
                      "nonsymmetric_other_5_and_7":[float(12-other),float(other)]},
                     default=int,indent=2))


if __name__ == "__main__":
    main()
