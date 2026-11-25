import ParityGames

/-! Run with `lake env lean Check.lean`. -/

open ParityGames OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.OracleSpec

-- The upstream theorem and the theorems of this project use only the three standard axioms.
#print axioms PriceGame.extremalSignRecovery
#print axioms parityGames_polynomial
#print axioms parityGames_in_P
#check @parityGames_in_P
#print axioms GameInstance.winner_eq_true_iff
#print axioms output_iff
#print axioms ParityGame.evenWins_or_oddWins

-- The oracle is ordinary executable code.
-- A game with 3 vertices: 0 -> 0, 0 -> 1, 1 -> 2, 2 -> 1. Even wins from 0 by moving to 1.
def G3 : ParityGame 3 where
  even := ![true, false, true]
  prio := ![1, 2, 3]
  edge := fun i j => (i.val, j.val) ∈ [(0, 0), (0, 1), (1, 2), (2, 1)]
  total := by decide

#eval ParityGame.bigR 3 4
#eval replyBit G3 4 0 (priceQuery (N := 3) 0 ![0, 0, 0])
#eval replyBit G3 4 0 (priceQuery (N := 3) 1 ![0, 0, 0])
#eval replyBit G3 4 0 (priceQuery (N := 3) 0 ![0, 700000, 700000])
