"""Enumerate the two knob experiments. Python standard library only."""
from itertools import product


def pair_of_relations(x):
    # 1+2=3 fixes the second knob at y=x+1. Now impose 1+8=9.
    return x**3 + 1 - (x+1)**2


def five_relations(m):
    # 2+3=5 and 2+5=7 eliminate the knobs for 5 and 7.
    # The three residuals come from 3+4=7, 3+5=8, and 2+7=9.
    return {(x,y) for x,y in product(range(m),repeat=2)
            if all(r % m == 0 for r in (x*x-2*x, x**3-x-2*y, y*y-3*x-y))}


if __name__ == "__main__":
    for m in (2,3,4,9,27,36):
        print("1+2=3 and 1+8=9:", m, [x for x in range(m) if pair_of_relations(x)%m==0])
    assert [pair_of_relations(x)%27 for x in (5,14,23)] == [9]*3
    for m in (2,3,4,6,9,12,30):
        observed = five_relations(m)
        predicted = {(2*e%m,3*e%m) for e in range(m) if e*e%m==e}
        assert observed == predicted
        print("five relations:", m, sorted(observed))
