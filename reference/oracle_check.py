"""Sanity check of the reduction  parity game -> anchored sign oracle.

This file does NOT implement the price search of the OpenAI paper.  It only
checks, on small random games and with exact rational arithmetic, the two facts
that the reduction needs:

  (A) separation:   Even wins from a  <=>  v_a >= 3/4,   Odd wins  <=>  v_a <= 1/4;
  (B) consistency:  the reply  [T_i(x) > x_i]  is the hidden sign at every
      minimiser of the adjusted cost, for the hidden costs used in the proof.

Conventions (same as the Lean file): min-parity, Even = Max, vertex priorities,
t = 1/(8n), stop probability s_i = t^(prio_i+1), reward 1 on even priorities,
R = 4 * (8n)^d.
"""
import itertools, random, sys
from fractions import Fraction as F
from math import floor

def stops(n, prio):
    t = F(1, 8 * n)
    return [t ** (q + 1) for q in prio]

def lasso_value(n, f, s, r):
    """Exact values of the chain i -> f[i] with stop probability s and reward r."""
    val = [None] * n
    for a in range(n):
        if val[a] is not None:
            continue
        path, seen = [], {}
        x = a
        while x not in seen and val[x] is None:
            seen[x] = len(path); path.append(x); x = f[x]
        if val[x] is None:                      # closed a new cycle at x
            cyc = path[seen[x]:]
            num, prod = F(0), F(1)
            for y in cyc:
                num += prod * s[y] * r[y]; prod *= 1 - s[y]
            val[x] = num / (1 - prod)
            for y in reversed(cyc[1:]):
                val[y] = s[y] * r[y] + (1 - s[y]) * val[f[y]]
            path = path[:seen[x]]
        for y in reversed(path):
            val[y] = s[y] * r[y] + (1 - s[y]) * val[f[y]]
    return val

def cycle_min_prio(f, prio, a):
    seen, x = {}, a
    order = []
    while x not in seen:
        seen[x] = len(order); order.append(x); x = f[x]
    return min(prio[y] for y in order[seen[x]:])

def solve(n, owner, prio, succ):
    """Brute force over positional strategies. Returns (v, even_wins)."""
    s = stops(n, prio); r = [F(1 - q % 2) for q in prio]
    ev = [i for i in range(n) if owner[i] == 0]
    od = [i for i in range(n) if owner[i] == 1]
    best, wins = [F(-1)] * n, [False] * n
    for se in itertools.product(*[succ[i] for i in ev]):
        worst, allwin = [F(2)] * n, [True] * n
        for so in itertools.product(*[succ[i] for i in od]):
            f = [None] * n
            for i, j in zip(ev, se): f[i] = j
            for i, j in zip(od, so): f[i] = j
            val = lasso_value(n, f, s, r)
            for a in range(n):
                worst[a] = min(worst[a], val[a])
                if cycle_min_prio(f, prio, a) % 2 == 1: allwin[a] = False
        for a in range(n):
            best[a] = max(best[a], worst[a]); wins[a] = wins[a] or allwin[a]
    return best, wins, s, r

def T(i, x, owner, succ, s, r):
    vals = [s[i] * r[i] + (1 - s[i]) * x[j] for j in succ[i]]
    return max(vals) if owner[i] == 0 else min(vals)

def check(seed, trials_per_game=200):
    rng = random.Random(seed)
    n = rng.randint(1, 5); d = rng.randint(1, 4)
    owner = [rng.randint(0, 1) for _ in range(n)]
    prio = [rng.randrange(d) for _ in range(n)]
    succ = [sorted(rng.sample(range(n), rng.randint(1, min(n, 3)))) for _ in range(n)]
    v, wins, s, r = solve(n, owner, prio, succ)
    for i in range(n):                                   # v solves Bellman
        assert T(i, v, owner, succ, s, r) == v[i]
    for a in range(n):                                   # (A)
        assert (v[a] >= F(3, 4)) == wins[a] and (v[a] <= F(1, 4)) == (not wins[a]), (seed, a, v)
    R = 4 * (8 * n) ** d
    for a in range(n):
        positive = wins[a]
        cost = [floor(R * (1 - v[j])) if positive else floor(R * v[j]) for j in range(n)]
        assert all(0 <= c <= R for c in cost)
        for _ in range(trials_per_game):
            mode = rng.randrange(3)
            if mode == 0:      # prices hugging the hidden costs: many ties and near ties
                p = [F(-c if positive else c) + F(rng.randint(-3, 3), rng.choice([1, 2, 3])) for c in cost]
            elif mode == 1:    # arbitrary rationals at the scale of R
                p = [F(rng.randint(-2 * R, 2 * R), rng.randint(1, 50)) for _ in range(n)]
            else:              # small integers
                p = [F(rng.randint(-5, 5)) for _ in range(n)]
            x = [F(1, 2) + (p[j] - p[a]) / R for j in range(n)]
            adj = [cost[j] + (p[j] if positive else -p[j]) for j in range(n)]
            m = min(adj)
            for i in range(n):
                if adj[i] == m:                           # (B)
                    reply = T(i, x, owner, succ, s, r) > x[i]
                    assert reply == positive, (seed, a, i, p)
    return n

if __name__ == "__main__":
    games = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    for seed in range(games):
        check(seed)
    print(f"ok: {games} random games, separation and oracle consistency hold")
