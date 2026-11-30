# Parity games in polynomial time

This project constructs a polynomial time algorithm for parity games, with a Lean proof.
It relies on the Lean development of
[Strongly polynomial linear programming](https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026)
(OpenAI, November 24, 2026): the price search behind `PriceGame.extremalSignRecovery`
and its library of polynomial-time procedures.
Everything built on top is proved in Lean (2150 lines).

The project does not use the main Theorem 11 of the paper (the games theorem), it takes a shorter route.

## Exposition

A human-readable walkthrough of the proof is available in [`paper/parity_games_in_P.pdf`](paper/parity_games_in_P.pdf).

It is structured as a math paper (abstract, introduction, lemmas, theorems with proofs)
and covers every file in the project. It includes:

- Concrete worked examples (a 4-vertex game and the `G3` example from `Check.lean`)
  with hand-traced oracle queries
- Intuition boxes explaining _why_ each construction is designed the way it is
- Full proof of the key energy estimate (`loss_le_quarter`) with the two-phase argument
  spelled out step by step
- A dependency diagram of the proof sections
- Discussion of axioms (only `propext`, `funext`, `Classical.choice`)

The LaTeX source is at [`paper/parity_games_in_P.tex`](paper/parity_games_in_P.tex).

## The final statement

```lean
theorem parityGames_in_P :
    Nonempty (Turing.TM2ComputableInPolyTime GameInstance.encode (fun b : Bool => [b])
      GameInstance.winner)
```

A Turing machine computes the winner of a parity game in time polynomial in the length of the input word.
`Turing.TM2ComputableInPolyTime` is the notion of polynomial time of Mathlib.

- A `GameInstance` is a parity game on `Fin N` many vertices together with a start vertex.
- `GameInstance.encode` is the encoded input. For each vertex it lists the owner, the priority and the successors. Priorities and vertex names are written in unary.
- `GameInstance.winner` is `true` when Eve wins from the start vertex. `winner_eq_true_iff` and `winner_eq_false_iff` say that this holds for general strategies as well as for positional ones.

We use min-parity: Eve wins a play when the least priority seen infinitely often is even.
Priorities label vertices (sorry Antonio!).

## The oracle statement

This is the first theorem of the project.

```lean
theorem parityGames_polynomial :
    ∃ (p : BitProgram) (coefficient degree : ℕ),
      ∀ (N d : ℕ) (G : ParityGame N), (∀ i, G.prio i < d) → ∀ a : Fin N,
        p.ComputesWithin (oracle G d a) (priceInput (ParityGame.bigR N d) a)
          (coefficient * (5 * (N + 1) * (d + 1)) ^ degree)
          (fun _ output =>
            (output = [true] ∧ G.EveWins a) ∨ (output = [false] ∧ G.AdamWins a))
```

There is one fixed bit machine `p` and one fixed polynomial. For every parity
game `G` with `N` vertices and priorities below `d`, and every start vertex `a`, the
machine halts within `coefficient * (5 (N+1) (d+1)) ^ degree` bit steps. It prints `true`
if Eve wins from `a` and `false` if Adam wins from `a`.

The machine sees the game only through an oracle.
The step count includes every bit that the machine writes to the oracle and every bit that it reads back.
The oracle is the explicit function `replyBit`.

`output_iff` adds that the answer does not depend on the kind of strategy: the output is
`true` exactly when Eve wins with some history-dependent strategy, and `false` exactly
when Adam does.

## Files

| File                           | Content                                                     |
| ------------------------------ | ----------------------------------------------------------- |
| `ParityGames/Basic.lean`       | Games, plays, winning, positional strategies                |
| `ParityGames/Discount.lean`    | Stopping game, the key estimate, existence of the value     |
| `ParityGames/Determinacy.lean` | Separation and positional determinacy                       |
| `ParityGames/General.lean`     | History-dependent strategies change nothing                 |
| `ParityGames/Sign.lean`        | The reply function and its consistency                      |
| `ParityGames/Oracle.lean`      | Query parser, link to the upstream machine, oracle theorem  |
| `ParityGames/Proc/Wire.lean`   | Procedures that read rationals from a query word            |
| `ParityGames/Proc/Reply.lean`  | The reply of step 4 as a polynomial-time procedure          |
| `ParityGames/Proc/Encode.lean` | Encoding of a game, and the reply procedure is the oracle   |
| `ParityGames/Proc/Loop.lean`   | One round without oracle, and its link to upstream sessions |
| `ParityGames/Proc/Main.lean`   | Size bounds and the final theorem `parityGames_in_P`        |
| `Check.lean`                   | Axiom report and a small run of the oracle                  |
| `OAI/`                         | Upstream files, unchanged, Apache 2.0                       |
| `reference/oracle_check.py`    | Exact numerical test of the reduction                       |

## Rebuild

```sh
lake exe cache get
lake build
lake env lean Check.lean
python3 reference/oracle_check.py 3000
```

The upstream files take about 35 minutes on 4 cores. The parity game files take seconds.
