import ParityGames.Sign
import ParityGames.General
import OAI.Optimization.LinearProgramming.PriceGame.ExtremalSign
import OAI.Optimization.LinearProgramming.OracleSpec.PriceEncoding

/-!
# Parity games through the extremal sign recovery theorem

The file `OAI/…/PriceGame/ExtremalSign.lean` (copied verbatim from `openai/math`) proves
`extremalSignRecovery`: one fixed bit machine recovers a hidden sign from an oracle that
is only forced to tell the truth at the minimisers of a hidden cost function, in bit time
polynomial in the number `N` of coordinates and in `log R`, where `R` bounds the costs.

Here we plug a parity game into that machine. The oracle is the explicit function
`replyBit`: it parses the query, builds a point of the stopping game, and compares one
coordinate with its Bellman update. The main theorem is `parityGames_polynomial`.
-/

namespace ParityGames

open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.OracleSpec

/-! ## Parsing a query word -/

/-- Inverse of `frame`: read a framed word, return it together with the rest. -/
def unframe : Word → Option (Word × Word)
  | [] => none
  | false :: rest => some ([], rest)
  | [true] => none
  | true :: b :: rest => (unframe rest).map fun p => (b :: p.1, p.2)

theorem unframe_frame (u x : Word) : unframe (frame u ++ x) = some (u, x) := by
  induction u with
  | nil => simp [frame, unframe]
  | cons b bs ih =>
    change unframe (true :: b :: (frame bs ++ x)) = _
    simp [unframe, ih]

def decodeNat (w : Word) : Option (ℕ × Word) :=
  (unframe w).map fun p => (p.1.foldr Nat.bit 0, p.2)

theorem decodeNat_encodeNat (n : ℕ) (x : Word) : decodeNat (encodeNat n ++ x) = some (n, x) := by
  simp [decodeNat, encodeNat, unframe_frame, natBits_decode]

def decodeRat : Word → Option (ℚ × Word)
  | [] => none
  | s :: w =>
    (decodeNat w).bind fun p => (decodeNat p.2).map fun r =>
      ((if s then -(p.1 : ℚ) else (p.1 : ℚ)) / (r.1 : ℚ), r.2)

theorem decodeRat_encodeRat (x : ℚ) (y : Word) : decodeRat (encodeRat x ++ y) = some (x, y) := by
  have hnum : (if x.num < 0 then -((x.num.natAbs : ℕ) : ℚ) else ((x.num.natAbs : ℕ) : ℚ)) =
      (x.num : ℚ) := by
    have hc : ((x.num.natAbs : ℕ) : ℚ) = (((x.num.natAbs : ℕ) : ℤ) : ℚ) :=
      (Int.cast_natCast _).symm
    split_ifs with h
    · have h1 : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by omega
      rw [hc, h1, Int.cast_neg, neg_neg]
    · have h1 : ((x.num.natAbs : ℕ) : ℤ) = x.num := by omega
      rw [hc, h1]
  simp only [encodeRat, List.cons_append, List.append_assoc, decodeRat, decodeNat_encodeNat,
    Option.bind_some, Option.map_some, decide_eq_true_eq, hnum]
  rw [Rat.num_div_den]

def decodeRats : ℕ → Word → Option (List ℚ × Word)
  | 0, w => some ([], w)
  | n + 1, w => (decodeRat w).bind fun p => (decodeRats n p.2).map fun r => (p.1 :: r.1, r.2)

theorem decodeRats_encode (l : List ℚ) (y : Word) :
    decodeRats l.length (l.flatMap encodeRat ++ y) = some (l, y) := by
  induction l with
  | nil => simp [decodeRats]
  | cons q qs ih =>
    simp [decodeRats, List.flatMap_cons, List.append_assoc, decodeRat_encodeRat, ih]

/-- Read a designated coordinate and `N` prices. -/
def decodeQuery (N : ℕ) (w : Word) : Option (ℕ × List ℚ) :=
  (decodeNat w).bind fun p => (decodeRats N p.2).map fun r => (p.1, r.1)

theorem decodeQuery_priceQuery {N : ℕ} (i : Fin N) (prices : Fin N → ℚ) :
    decodeQuery N (priceQuery i prices) = some (i.val, List.ofFn prices) := by
  have h := decodeRats_encode (List.ofFn prices) []
  rw [List.length_ofFn, List.append_nil] at h
  simp [decodeQuery, priceQuery, decodeNat_encodeNat, h]

/-! ## The oracle of a parity game -/

/-- The one-bit reply to a query word: parse it, then compare coordinate `i` of the point
with its Bellman update. Malformed words get the reply `false`. -/
def replyBit {N : ℕ} (G : ParityGame N) (d : ℕ) (a : Fin N) (w : Word) : Bool :=
  match decodeQuery N w with
  | some (i, l) => if h : i < N then G.answer d a ⟨i, h⟩ (fun j => l.getD j.val 0) else false
  | none => false

theorem replyBit_priceQuery {N : ℕ} (G : ParityGame N) (d : ℕ) (a i : Fin N)
    (prices : Fin N → ℚ) : replyBit G d a (priceQuery i prices) = G.answer d a i prices := by
  have hp : (fun j : Fin N => (List.ofFn prices).getD j.val 0) = prices := by
    funext j
    simp [List.getD_eq_getElem?_getD]
  simp only [replyBit, decodeQuery_priceQuery, Fin.is_lt, dite_true, Fin.eta, hp]

/-- The oracle handed to the price machine. It ignores the history. -/
def oracle {N : ℕ} (G : ParityGame N) (d : ℕ) (a : Fin N) : WordOracle :=
  fun _ w => [replyBit G d a w]

/-! ## Every recorded answer comes from the oracle -/

theorem tick_transcript (p : BitProgram) (o : WordOracle) (P : Word × Word → Prop)
    (hP : ∀ hist q, P (q, o hist q)) {c c' : p.Config} {k : ℕ}
    (h : p.tick o c = some (k, c')) (hc : ∀ e ∈ c.transcript, P e) :
    ∀ e ∈ c'.transcript, P e := by
  unfold BitProgram.tick at h
  cases hpc : c.pc with
  | none => simp [hpc] at h
  | some q =>
    simp only [hpc, Option.bind_eq_bind, Option.bind_some] at h
    split at h <;> simp only [pure, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨-, rfl⟩ := h
    all_goals first
      | exact hc
      | (intro e he
         simp only [List.mem_cons] at he
         rcases he with rfl | he
         · exact hP _ _
         · exact hc e he)

theorem run_transcript (p : BitProgram) (o : WordOracle) (P : Word × Word → Prop)
    (hP : ∀ hist q, P (q, o hist q)) {c c' : p.Config} {n : ℕ} (h : p.Run o c n c')
    (hc : ∀ e ∈ c.transcript, P e) : ∀ e ∈ c'.transcript, P e := by
  induction h with
  | refl c => exact hc
  | step ht _ ih => exact ih (tick_transcript p o P hP ht hc)

/-! ## The main theorem -/

/-- If a transcript satisfies the postcondition of the sign machine, and every recorded
answer is the reply of the parity game oracle, then the output bit is the winner. -/
theorem winner_of_pricePost {N d : ℕ} (G : ParityGame N) (hd : ∀ i, G.prio i < d) (a : Fin N)
    {hist : Transcript} {output : Word} (hpost : pricePost (ParityGame.bigR N d) a hist output)
    (htr : ∀ e ∈ hist, e.2 = [replyBit G d a e.1]) :
    (output = [true] ∧ G.EvenWins a) ∨ (output = [false] ∧ G.OddWins a) := by
  have hN : 0 < N := a.pos
  obtain ⟨-, -, hsign⟩ := hpost
  obtain ⟨v, hv⟩ := G.exists_isValue hN
  rcases G.value_dichotomy hv a with ⟨h34, hE⟩ | ⟨h14, hO⟩
  · refine Or.inl ⟨hsign true Set.univ (ParityGame.costEven d v) (Set.mem_univ _)
      (fun j _ => G.costEven_le hv hN d j) ?_, hE⟩
    intro i prices ans hmem _ hmin
    have e := htr _ hmem
    simp only at e
    rw [e, replyBit_priceQuery, G.answer_true hd hv a h34 i prices
      (fun j => by simpa [adjustedCost] using hmin j (Set.mem_univ j))]
  · refine Or.inr ⟨hsign false Set.univ (ParityGame.costOdd d v) (Set.mem_univ _)
      (fun j _ => G.costOdd_le hv hN d j) ?_, hO⟩
    intro i prices ans hmem _ hmin
    have e := htr _ hmem
    simp only at e
    rw [e, replyBit_priceQuery, G.answer_false hd hv a h14 i prices
      (fun j => by simpa [adjustedCost] using hmin j (Set.mem_univ j))]

/-- **Parity games, relative to the sign oracle.**

There is one fixed bit machine `p` and one polynomial such that, for every parity game `G`
with `N` vertices and priorities below `d`, and every start vertex `a`: running `p` with
the oracle `oracle G d a` halts within the polynomial bit budget, and its output is
`[true]` if Even wins from `a` and `[false]` if Odd wins from `a`.

The budget counts every bit written to and read from the oracle. -/
theorem parityGames_sign_machine :
    ∃ (p : BitProgram) (coefficient degree : ℕ),
      ∀ (N d : ℕ) (G : ParityGame N), (∀ i, G.prio i < d) → ∀ a : Fin N,
        p.ComputesWithin (oracle G d a) (priceInput (ParityGame.bigR N d) a)
          (coefficient * (N + (ParityGame.bigR N d + 1).log2 + 1) ^ degree)
          (fun _ output =>
            (output = [true] ∧ G.EvenWins a) ∨ (output = [false] ∧ G.OddWins a)) := by
  obtain ⟨p, coefficient, degree, h⟩ := PriceGame.extremalSignRecovery
  refine ⟨p, coefficient, degree, fun N d G hd a => ?_⟩
  have hN : 0 < N := a.pos
  obtain ⟨elapsed, c, hrun, hle, hhalt, hpost⟩ :=
    h N (ParityGame.bigR N d) hN (ParityGame.bigR_pos hN d) a (fun _ w => replyBit G d a w)
  refine ⟨elapsed, c, hrun, hle, hhalt, ?_⟩
  have htr : ∀ e ∈ c.transcript, e.2 = [replyBit G d a e.1] :=
    run_transcript p _ (fun e => e.2 = [replyBit G d a e.1]) (fun _ _ => rfl) hrun
      (by simp [BitProgram.initial])
  exact winner_of_pricePost G hd a hpost htr

/-! ## A plain polynomial bound -/

theorem log2_bigR_le {N : ℕ} (hN : 0 < N) (d : ℕ) :
    (ParityGame.bigR N d + 1).log2 ≤ d * (N.log2 + 4) + 3 := by
  have h8 : 8 * N ≤ 2 ^ (N.log2 + 4) := by
    have := Nat.lt_log2_self (n := N)
    rw [pow_succ] at this
    have e : 2 ^ (N.log2 + 4) = 2 ^ N.log2 * 16 := by rw [pow_add]; norm_num
    omega
  have hpow : (8 * N) ^ d ≤ 2 ^ (d * (N.log2 + 4)) := by
    rw [mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left h8 d
  have hpos : 0 < (8 * N) ^ d := by positivity
  have hlt : ParityGame.bigR N d + 1 < 2 ^ (d * (N.log2 + 4) + 3 + 1) := by
    have e : 2 ^ (d * (N.log2 + 4) + 3 + 1) = 16 * 2 ^ (d * (N.log2 + 4)) := by
      rw [pow_add, pow_add]; norm_num; ring
    rw [e]
    unfold ParityGame.bigR
    omega
  have := (Nat.log2_lt (by omega)).mpr hlt
  omega

theorem computesWithin_mono {p : BitProgram} {o : WordOracle} {input : Word}
    {b b' : ℕ} {post : Transcript → Word → Prop} (h : p.ComputesWithin o input b post)
    (hb : b ≤ b') : p.ComputesWithin o input b' post := by
  obtain ⟨elapsed, c, hrun, hle, rest⟩ := h
  exact ⟨elapsed, c, hrun, hle.trans hb, rest⟩

/-- **Parity games in polynomial time, relative to an explicit and cheap oracle.**

One fixed bit machine decides the winner of every parity game with `N` vertices and
priorities below `d`, from every start vertex, in at most
`coefficient * (5 * (N + 1) * (d + 1)) ^ degree` bit steps. Every bit exchanged with the
oracle `oracle G d a` is counted. That oracle is the explicit function `replyBit`:
it parses the query and does one Bellman comparison at one vertex, with rational numbers. -/
theorem parityGames_polynomial :
    ∃ (p : BitProgram) (coefficient degree : ℕ),
      ∀ (N d : ℕ) (G : ParityGame N), (∀ i, G.prio i < d) → ∀ a : Fin N,
        p.ComputesWithin (oracle G d a) (priceInput (ParityGame.bigR N d) a)
          (coefficient * (5 * (N + 1) * (d + 1)) ^ degree)
          (fun _ output =>
            (output = [true] ∧ G.EvenWins a) ∨ (output = [false] ∧ G.OddWins a)) := by
  obtain ⟨p, coefficient, degree, h⟩ := parityGames_sign_machine
  refine ⟨p, coefficient, degree, fun N d G hd a => computesWithin_mono (h N d G hd a) ?_⟩
  have hlog := log2_bigR_le a.pos d
  have hN : N.log2 ≤ N := Nat.log2_le_self N
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  have h1 : d * (N.log2 + 4) ≤ d * (N + 4) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The output bit is the winner: it is `[true]` exactly when Even wins from `a`
(with any kind of strategy), and `[false]` exactly when Odd wins. -/
theorem output_iff {N : ℕ} (G : ParityGame N) (a : Fin N) {output : Word}
    (h : (output = [true] ∧ G.EvenWins a) ∨ (output = [false] ∧ G.OddWins a)) :
    (output = [true] ↔ G.EvenWinsGen a) ∧ (output = [false] ↔ G.OddWinsGen a) := by
  rw [← G.evenWins_iff_evenWinsGen, ← G.oddWins_iff_oddWinsGen]
  rcases h with ⟨rfl, hE⟩ | ⟨rfl, hO⟩
  · exact ⟨⟨fun _ => hE, fun _ => rfl⟩,
      ⟨fun h => by simp at h, fun hO => absurd ⟨hE, hO⟩ (G.not_evenWins_and_oddWins a)⟩⟩
  · exact ⟨⟨fun h => by simp at h, fun hE => absurd ⟨hE, hO⟩ (G.not_evenWins_and_oddWins a)⟩,
      ⟨fun _ => hO, fun _ => rfl⟩⟩

end ParityGames
