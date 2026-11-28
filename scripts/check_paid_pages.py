"""Compare algebraic acquisition schedules with exact adaptive decision trees."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


def span(rows):
    vectors = {0}
    for row in rows:
        vectors.update([v ^ row for v in vectors])
    return frozenset(vectors)


def basis(rows):
    chosen = []
    for row in sorted(rows):
        if row not in span(chosen):
            chosen.append(row)
    return tuple(chosen)


def bits(rows, x):
    return tuple((row & x).bit_count() % 2 for row in rows)


def subsets(n):
    return (s for k in range(n+1) for s in combinations(range(n), k))


def cheapest_cover(prepared, demand, pages):
    options = []
    for subset in subsets(len(pages)):
        rows = list(prepared) + [r for i in subset for r in pages[i][1]]
        if set(demand) <= span(rows):
            options.append((sum(pages[i][0] for i in subset), subset, rows))
    return min(options, default=None)


def solve_coefficients(rows, d):
    for s in subsets(len(rows)):
        value = 0
        for i in s:
            value ^= rows[i]
        if value == d:
            return s
    raise AssertionError("Chosen pages failed to synthesize the requested row")


def adaptive_cost(pre, target, pages):
    """Truth-table minimax. It does not know that any observation is linear."""
    @cache
    def cost(fiber, remaining):
        if len({target[x] for x in fiber}) <= 1:
            return 0
        optimum = float("inf")
        for i in remaining:
            groups = defaultdict(list)
            for x in fiber:
                groups[pages[i][1][x]].append(x)
            if len(groups) == 1:
                continue
            tail = tuple(j for j in remaining if j != i)
            worst = max(cost(tuple(group), tail) for group in groups.values())
            optimum = min(optimum, pages[i][0] + worst)
        return optimum

    groups = defaultdict(list)
    for x, v in enumerate(pre):
        groups[v].append(x)
    return max(cost(tuple(group), tuple(range(len(pages)))) for group in groups.values())


def direct_fixed_cost(pre, target, pages):
    choices = []
    for s in subsets(len(pages)):
        table = defaultdict(set)
        for x, value in enumerate(pre):
            table[(value,tuple(pages[i][1][x] for i in s))].add(target[x])
        if all(len(vals) == 1 for vals in table.values()):
            choices.append(sum(pages[i][0] for i in s))
    return min(choices,default=float("inf"))


def validate_dictionary(pages, spaces):
    states = range(8)
    page_tables = [(w,[bits(rows,x) for x in states]) for w,rows in pages]
    histogram = Counter()
    instances = responses = 0
    for prep, demand in product(spaces, repeat=2):
        early = [bits(prep,x) for x in states]
        truth = [bits(demand,x) for x in states]
        adaptive = adaptive_cost(early, truth, page_tables)
        fixed = cheapest_cover(prep, demand, pages)
        optimum = float("inf") if fixed is None else fixed[0]
        assert optimum == adaptive
        histogram[str(optimum)] += 1
        instances += 1
        if fixed is None:
            continue
        _,_,rows = fixed
        program = [solve_coefficients(rows, d) for d in demand]
        for x in states:
            record = bits(rows,x)
            result = tuple(sum(record[i] for i in instructions)%2 for instructions in program)
            assert result == truth[x]
            responses += 1
    return {"instances":instances,"decoded":responses,"worst_cost_histogram":dict(histogram)}


def nonlinear_controls():
    xs = list(product(range(2), repeat=3))
    pages = [(1,[x[i] for x in xs]) for i in range(3)]
    mux = [a if s==0 else b for s,a,b in xs]
    costs = (adaptive_cost([0]*len(xs), mux, pages),direct_fixed_cost([0]*len(xs),mux,pages))
    assert costs == (2,3)
    xs = list(product(range(2), repeat=4))
    early = [(s, c ^ (a if s==0 else b)) for s,a,b,c in xs]
    need = [c for s,a,b,c in xs]
    pages = [(1,[x[i] for x in xs]) for i in (1,2)]
    mixed = (adaptive_cost(early,need,pages),direct_fixed_cost(early,need,pages))
    assert mixed == (1,2)
    return {"nonlinear_demand_adaptive_fixed":costs,"nonlinear_preparation_adaptive_fixed":mixed,
            "second_preparation_bits":2,"second_cold_bits_stored":2}


def constructions():
    def syndrome(x):
        ans=0
        for i in range(7):
            if x & (1<<i): ans ^= i+1
        return ans
    code = basis(x for x in range(128) if syndrome(x)==0)
    assert len(code)==4
    work = Counter()
    for d in range(128):
        s = syndrome(d)
        chosen = (1<<(s-1)) if s else 0
        assert (d^chosen) in span(code)
        program = solve_coefficients(code, d^chosen)
        for x in range(128):
            msg=bits(code,x)
            assert (sum(msg[i] for i in program) + (x & chosen).bit_count())%2==bits([d],x)[0]
        work[len(program) + bool(chosen)] += 1
    assert 2**3*(1+7) < 2**7 == 2**4*(1+7)
    def evaluate(x, a, p):
        acc=0
        for v in x: acc=(a*acc+v)%p
        return acc
    histories = list(product(range(5),repeat=3))
    classes=[]
    for n in range(4):
        signatures={tuple(evaluate(x,a,5) for a in range(n)) for x in histories}
        assert len(signatures)==5**n
        classes.append(len(signatures))
    for a in (Fraction(0), Fraction(1,4), Fraction(3,4), Fraction(1)):
        y=(1+a)/2
        assert max(abs(1-y),abs(a-y))==(1-a)/2
    families=[s for s in subsets(3) if s]
    weights={s:10 if len(s)==1 else 1 for s in families}
    hit=[sum(w for s,w in weights.items() if i in s) for i in range(3)]
    assert hit==[13,13,13] and sum(weights.values())==34
    assert all(tuple(sorted(set(s)|set(t))) in families for s,t in product(families,repeat=2))
    assert all(any(i not in s for s in families) for i in range(3))
    return {"covering":{"basis":code,"prepared_parities":4,"coordinate_probes_worst_case":1,
                         "all_query_input_pairs":128**2,"total_parities_consumed_histogram":dict(work),
                         "early_naive_xor_gates":sum(x.bit_count()-1 for x in code),"cold_raw_bits":7},
            "decay":{"field":5,"length":3,"distinct_late_settings":list(range(4)),"signatures":classes},
            "resources":{"members":len(families),"weighted_inclusion_numerators":hit,"denominator":34,
                         "budget_union_witness":[[0],[1]]}}


def main():
    c=ArgumentParser(description=__doc__); c.add_argument("--smoke",action="store_true"); c.add_argument("--out",type=Path); args=c.parse_args()
    assert span((1,2))=={0,1,2,3} and bits((1,3),3)==(1,0)
    controls=nonlinear_controls()
    if args.smoke:
        print("Finite nonlinear controls passed");return
    if not args.out or args.out.exists(): c.error("Select a fresh output file")
    # Canonicalize the span, since different generating sets have different greedy bases.
    spaces=sorted({basis(span(s)) for s in subsets(8)})
    assert Counter(map(len,spaces))=={0:1,1:7,2:7,3:1}
    dictionaries={"coordinates":[(1,(1,)),(1,(2,)),(1,(4,))],
                  "priced_overlapping":[(3,(1,2)),(1,(3,)),(2,(5,6)),(1,(4,))],
                  "deficient":[(2,(3,)),(1,(0,)),(1,(3,))],
                  "held_out":[(4,(7,3)),(1,(5,)),(2,(1,6)),(3,(4,)),(1,(0,))]}
    out={"nonlinear":controls,"constructions":constructions(),
         "systematic":{name:validate_dictionary(pages,spaces) for name,pages in dictionaries.items()}}
    with args.out.open("x",encoding="utf-8",newline="\n") as f:
        json.dump(out,f,indent=2,sort_keys=True); f.write("\n")
    print(sum(v["instances"] for v in out["systematic"].values()),"decision-tree optima")


if __name__=="__main__":main()
