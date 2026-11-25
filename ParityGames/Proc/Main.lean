import ParityGames.Proc.Loop

/-!
# Parity games are decidable in polynomial time

`parityGames_in_P` is the final statement: the function that maps a parity game and a
start vertex to the winner is computable in polynomial time by a Turing machine, in the
sense of Mathlib's `Turing.TM2ComputableInPolyTime`. No oracle appears.

The machine is built from three procedures: `startP` writes the initial state, `stepP`
runs the price machine for one round and answers its query, and `extractP` reads the
answer. Upstream's `Fuel.boundedReachable` iterates the step a polynomial number of times.
-/

namespace ParityGames

open OAI OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.OracleSpec
open OAI.Optimization.LinearProgramming.PriceGame
open OAI.Optimization.LinearProgramming.PriceGame.Control

/-- An instance of the problem: a parity game and a start vertex. -/
structure GameInstance where
  N : ℕ
  G : ParityGame N
  a : Fin N

namespace GameInstance

/-- The instance as plain data. -/
def inst (x : GameInstance) : Inst := (x.G.toRaw, x.a.val)

/-- The input word of the Turing machine. For each vertex it lists the owner, the
priority and the successors. Priorities and vertex names are written in unary. -/
def encode (x : GameInstance) : List Bool := iCode x.inst

/-- The winner: `true` if Even wins from the start vertex. -/
noncomputable def winner (x : GameInstance) : Bool := by
  classical exact decide (x.G.EvenWins x.a)

/-- The public input given to the price machine. -/
def pub (x : GameInstance) : PublicInput := ⟨x.N, ParityGame.bigR x.N x.G.dOf, x.a⟩

/-- The first state of the loop. -/
def initSt (x : GameInstance) : St := .inr (.inl x.pub, x.inst)

theorem winner_eq_true_iff (x : GameInstance) : x.winner = true ↔ x.G.EvenWinsGen x.a := by
  classical
  rw [← x.G.evenWins_iff_evenWinsGen]
  simp [winner]

theorem winner_eq_false_iff (x : GameInstance) : x.winner = false ↔ x.G.OddWinsGen x.a := by
  classical
  rw [← x.G.oddWins_iff_oddWinsGen]
  simp [winner, x.G.evenWins_iff_not_oddWins]

end GameInstance

/-! ## The initial state -/

abbrev tupCode : ℕ × (ℕ × (ℕ × (ℕ × Unit))) → List Bool :=
  prodCode unaryCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits emptyCode)))

/-- Number of vertices (twice), the cost bound, the start vertex. -/
def rawTuple (c : Inst) : ℕ × (ℕ × (ℕ × (ℕ × Unit))) :=
  (c.1.length, (c.1.length, (rawR c.1, (c.2, ()))))

noncomputable def rawTupleP : Procedure iCode tupCode rawTuple := by
  let g := first gCode unaryCode
  exact (((OAI.ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength vCode vDefault).comp g).pair
    (((listLength vCode vDefault).comp g).pair ((rawRProc.comp g).pair
      ((unaryToBits.comp (second gCode unaryCode)).pair
        (constant iCode emptyCode ()))))).congrFun (fun _ => rfl)

/-- These four numbers, written with the library codes, are the padded public input. -/
theorem tup_eq (x : GameInstance) : tupCode (rawTuple x.inst) = eiPad x.pub := by
  simp [tupCode, rawTuple, GameInstance.inst, GameInstance.pub, eiPad, unaryGoods, encodeInput,
    priceInput, encodeNat, prodCode, pairBits, quoteBits_eq_frame, emptyCode,
    ParityGame.rawR_toRaw]

noncomputable def startP : Procedure GameInstance.encode stCode GameInstance.initSt := by
  let e1 := (prepend tupCode [false]).comp rawTupleP
  let e2 := e1.pair (identity iCode)
  let e3 := (prepend (prodCode (fun t => [false] ++ tupCode t) iCode) [true]).comp e2
  exact (e3.precompose GameInstance.inst).result (ec := stCode) (h := GameInstance.initSt) (by
    intro x
    change [true] ++ pairBits ([false] ++ tupCode (rawTuple x.inst)) (iCode x.inst) = _
    rw [tup_eq]
    rfl)

/-! ## Size bounds -/

theorem gCode_length (g : RawGame) :
    (g.map fun v => v.2.1).sum + g.length + 1 ≤ (gCode g).length := by
  induction g with
  | nil => simp [listCode]
  | cons v g ih =>
    have h := listCode_length_cons vCode v g
    have hv : v.2.1 ≤ (vCode v).length := by
      simp only [prodCode, pairBits_length, unaryCode, List.length_replicate]
      omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change _ ≤ (listCode vCode (v :: g)).length
    rw [h]
    change (g.map fun v => v.2.1).sum + g.length + 1 ≤ (listCode vCode g).length at ih
    omega

theorem encode_length (x : GameInstance) : (gCode x.G.toRaw).length ≤ x.encode.length := by
  simp only [GameInstance.encode, GameInstance.inst, prodCode, pairBits_length]
  omega

theorem N_le_length (x : GameInstance) : x.N ≤ x.encode.length := by
  have h1 := gCode_length x.G.toRaw
  have h2 := encode_length x
  rw [x.G.toRaw_length] at h1
  omega

theorem dOf_le_length (x : GameInstance) : x.G.dOf ≤ x.encode.length := by
  have h1 := gCode_length x.G.toRaw
  have h2 := encode_length x
  unfold ParityGame.dOf rawD
  omega

/-- Bounds the size parameter of the price machine by the input length. -/
noncomputable def Ypoly : Polynomial ℕ := Polynomial.X ^ 2 + 5 * Polynomial.X + 5

theorem Ypoly_eval (l : ℕ) : Ypoly.eval l = l ^ 2 + 5 * l + 5 := by
  simp [Ypoly]

theorem inputSize_le (x : GameInstance) :
    Campaign.inputSize x.N (ParityGame.bigR x.N x.G.dOf) ≤ Ypoly.eval x.encode.length := by
  have hN := N_le_length x
  have hd := dOf_le_length x
  have hlog := log2_bigR_le x.a.pos x.G.dOf
  have hlt : ParityGame.bigR x.N x.G.dOf + 1 < 2 ^ (x.G.dOf * (x.N.log2 + 4) + 3 + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_of_le hlog)
  have hsize : (ParityGame.bigR x.N x.G.dOf).size ≤ x.G.dOf * (x.N.log2 + 4) + 3 + 1 :=
    Nat.size_le.mpr (by omega)
  have hl : x.N.log2 ≤ x.N := Nat.log2_le_self _
  have hmul : x.G.dOf * (x.N.log2 + 4) ≤ x.encode.length * (x.encode.length + 4) :=
    Nat.mul_le_mul hd (by omega)
  rw [Ypoly_eval]
  unfold Campaign.inputSize
  nlinarith

/-- Number of loop steps. -/
noncomputable def ticks : Polynomial ℕ := (Control.Wire.queryPolynomial + 1).comp Ypoly

/-- Bound on the size of every state reached. -/
noncomputable def width : Polynomial ℕ :=
  2 * Control.Wire.dialoguePolynomial.comp Ypoly + Polynomial.X + 4

/-! ## Correctness of the run -/

theorem serializedPlay_answers {N : ℕ} {α : Type} (f : Word → Bool) (p : Computation N α)
    (past : Transcript) (hp : ∀ e ∈ past, e.2 = [f e.1]) :
    ∀ e ∈ (serializedPlay (fun _ w => f w) p past).2, e.2 = [f e.1] := by
  induction p generalizing past with
  | pure => exact hp
  | ask q next ih =>
    apply ih
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact hp _ he

/-- The loop reaches the winner within `ticks` steps, and its states stay small. -/
theorem run_spec (x : GameInstance) :
    ∃ (n : ℕ) (b : Bool), n ≤ ticks.eval x.encode.length ∧
      ((step (campaignSolver Campaign.rounds))^[n]) x.initSt = .inl (b, x.inst) ∧
      (∀ i, i < n → ∃ s', ((step (campaignSolver Campaign.rounds))^[i]) x.initSt = .inr (s', x.inst) ∧
        (evCode s').length ≤ (Control.Wire.dialoguePolynomial.comp Ypoly).eval x.encode.length) ∧
      b = x.winner := by
  classical
  let reply : Transcript → Word → Bool := fun _ w => replyBit x.G x.G.dOf x.a w
  obtain ⟨n, hn, sess⟩ := Control.Wire.reference_session_polynomial x.pub reply
  have hit := session_iterate x.inst x.pub reply (by
    intro h t ht q
    obtain ⟨input, replies⟩ := t
    change input = x.pub at ht
    subst ht
    exact (replyBit_priceQuery x.G x.G.dOf x.a q.index q.prices).trans
      (x.G.replyRaw_eq x.a q.index q.prices).symm) sess rfl
  have hpost := serializedPlay_post (R := ParityGame.bigR x.N x.G.dOf) (anchor := x.a)
    (campaignSolver Campaign.rounds x.pub)
    (fun h b hr => campaignSolver_recover x.pub (ParityGame.bigR_pos x.a.pos _) h b hr) reply
  have htr := serializedPlay_answers (replyBit x.G x.G.dOf x.a)
    (campaignSolver Campaign.rounds x.pub) [] (by simp)
  have hw := winner_of_pricePost x.G x.G.prio_lt_dOf x.a hpost htr
  have hbeq : (serializedPlay reply (campaignSolver Campaign.rounds x.pub) []).1 =
      (wirePlay reply (campaignSolver Campaign.rounds x.pub) []).1 :=
    congrArg Prod.fst (serializedPlay_eq_wirePlay reply (campaignSolver Campaign.rounds x.pub) [])
  have hy := inputSize_le x
  refine ⟨n, _, ?_, hit.1, ?_, ?_⟩
  · refine hn.trans ?_
    simp only [ticks, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.add_le_add_right (Procedure.eval_nat_mono _ hy) 1
  · intro i hi
    obtain ⟨s', e, hl⟩ := hit.2 i hi
    refine ⟨s', e, hl.trans ?_⟩
    rw [Polynomial.eval_comp]
    exact Procedure.eval_nat_mono _ hy
  · rcases hw with ⟨hb, hE⟩ | ⟨hb, hO⟩
    · exact hbeq.symm.trans ((List.cons.inj hb).1.trans (by simp [GameInstance.winner, hE]))
    · have hne : ¬ x.G.EvenWins x.a := fun hE => x.G.not_evenWins_and_oddWins x.a ⟨hE, hO⟩
      exact hbeq.symm.trans ((List.cons.inj hb).1.trans (by simp [GameInstance.winner, hne]))

theorem state_size (x : GameInstance) (i : ℕ) (_ : i < ticks.eval x.encode.length) :
    (stCode (((step (campaignSolver Campaign.rounds))^[i]) x.initSt)).length ≤
      width.eval x.encode.length := by
  obtain ⟨n, b, -, hrun, hpre, -⟩ := run_spec x
  have hw : width.eval x.encode.length =
      2 * (Control.Wire.dialoguePolynomial.comp Ypoly).eval x.encode.length +
        x.encode.length + 4 := by
    simp [width]
  have hc : x.encode.length =
      2 * (gCode x.inst.1).length + (unaryCode x.inst.2).length + 1 := by
    simp only [GameInstance.encode, prodCode, pairBits_length]
  rw [hw]
  by_cases h : i < n
  · obtain ⟨s', e, hl⟩ := hpre i h
    rw [e]
    simp only [sumCode, prodCode, pairBits_length, List.length_cons]
    omega
  · rw [Fuel.iterate_after_fixed hrun rfl (not_lt.mp h)]
    simp only [sumCode, prodCode, pairBits_length, List.length_cons, List.length_nil]
    omega

/-! ## The final statements -/

/-- A polynomial-time procedure that decides the winner of a parity game. -/
noncomputable def solveProc : Procedure GameInstance.encode boolCode GameInstance.winner :=
  (extractP.comp (Fuel.boundedReachable startP
    (stepP (campaignSolver Campaign.rounds) Native.dispatchProcedure) ticks width state_size)).congrFun (by
      intro x
      obtain ⟨n, b, hn, hrun, -, hb⟩ := run_spec x
      simp only [Function.comp_apply]
      rw [Fuel.iterate_after_fixed hrun rfl hn, ← hb]
      rfl)

/-- **Parity games are in P.**

The winner of a parity game is computable by a Turing machine in time polynomial in the
length of the input word. The input word lists, for each vertex, the owner, the priority
and the successors, with priorities and vertex names in unary.
`winner_eq_true_iff` says what the output means. -/
theorem parityGames_in_P :
    Nonempty (Turing.TM2ComputableInPolyTime GameInstance.encode (fun b : Bool => [b])
      GameInstance.winner) :=
  ⟨solveProc.toTM2⟩

end ParityGames
