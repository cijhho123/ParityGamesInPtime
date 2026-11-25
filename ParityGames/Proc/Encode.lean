import ParityGames.Proc.Reply

/-!
# Encoding a parity game

`ParityGame.toRaw` writes a game as a list of vertices. `replyRaw_eq` says that the
procedure of `Reply.lean`, run on this encoding, gives the reply `ParityGame.answer`.
-/

namespace ParityGames

open OAI OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

namespace ParityGame

variable {N : ℕ} (G : ParityGame N)

/-- The successors of a vertex, as a list of numbers. -/
def succList (i : Fin N) : List ℕ := ((List.finRange N).filter fun j => G.edge i j).map Fin.val

/-- The game as a list of vertices: owner, priority, successors. -/
def toRaw : RawGame := List.ofFn fun i : Fin N => (G.even i, (G.prio i, G.succList i))

/-- The priority bound used by the algorithm: the sum of all priorities, plus one. -/
def dOf : ℕ := rawD G.toRaw

@[simp] theorem toRaw_length : G.toRaw.length = N := by simp [toRaw]

theorem prio_lt_dOf (i : Fin N) : G.prio i < G.dOf := by
  have h : (G.toRaw.map fun v => v.2.1).sum = ∑ j, G.prio j := by
    simp [toRaw, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have h2 : G.prio i ≤ ∑ j, G.prio j :=
    Finset.single_le_sum (f := G.prio) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold dOf rawD
  omega

theorem rawR_toRaw : rawR G.toRaw = bigR N G.dOf := by
  simp [rawR, bigR, dOf]

theorem replyRaw_eq (a i : Fin N) (prices : Fin N → ℚ) :
    replyRaw ((G.toRaw, a.val), (i.val, List.ofFn prices)) = G.answer G.dOf a i prices := by
  set x : Inst × QData := ((G.toRaw, a.val), (i.val, List.ofFn prices)) with hx
  have hv : rawVertex x = (G.even i, (G.prio i, G.succList i)) := by
    simp [rawVertex, hx, toRaw, List.headD_eq_head?_getD, List.head?_drop]
  have hprice : ∀ k : Fin N, rawPrice x k.val = prices k := by
    intro k
    simp [rawPrice, hx, List.headD_eq_head?_getD, List.head?_drop]
  have hmin : min N i.val = i.val := min_eq_right i.isLt.le
  have hR : ((rawR x.1.1 : ℕ) : ℚ) = (bigR N G.dOf : ℚ) := by
    simp only [hx]; rw [G.rawR_toRaw]
  have hlen : x.1.1.length = N := by simp [hx]
  have hstop : rawStop x = G.stop i := by
    unfold rawStop
    rw [hv, hlen]
    simp only [stop, t]
    push_cast
    rw [one_div, inv_pow]
  have hrew : rawReward x = G.reward i := by
    simp [rawReward, hv, reward]
  have hK : rawK x = (point G.dOf a prices i, (G.stop i * G.reward i, (1 - G.stop i,
      (prices a, ((bigR N G.dOf : ℚ), (G.even i, List.ofFn prices)))))) := by
    simp only [rawK, hlen, hR, hstop, hrew, hv]
    rw [show x.1.2 = a.val from rfl, show x.2.1 = i.val from rfl, hmin, hprice, hprice]
    rfl
  have htest : ∀ j : Fin N, testX (rawK x) j.val =
      (decide (point G.dOf a prices i < G.stepQ i (point G.dOf a prices j)) ^^ G.even i) := by
    intro j
    have hj : ((List.ofFn prices).drop j.val).headD 0 = prices j := hprice j
    simp only [testX, hK, hj]
    congr 1
    rw [decide_eq_decide, Rat.num_neg, sub_neg]
    rfl
  have hsucc : ∀ n, n ∈ G.succList i ↔ ∃ j : Fin N, G.edge i j = true ∧ j.val = n := by
    intro n
    simp [succList]
  unfold replyRaw
  rw [hv]
  simp only
  unfold answer
  cases hown : G.even i
  · rw [Bool.xor_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro h j hij
      have := h (testX (rawK x) j.val) (List.mem_map.mpr ⟨j.val, (hsucc _).mpr ⟨j, hij, rfl⟩, rfl⟩)
      rw [htest, hown, Bool.xor_false] at this
      simpa using this
    · intro h b hb
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
      obtain ⟨j, hij, rfl⟩ := (hsucc n).mp hn
      rw [htest, hown, Bool.xor_false]
      simpa using h j hij
  · simp only [↓reduceIte]
    rw [Bool.eq_iff_iff, Bool.xor_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_iff]
    constructor
    · rintro ⟨b, hb, hfalse⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
      obtain ⟨j, hij, rfl⟩ := (hsucc n).mp hn
      rw [htest, hown, Bool.xor_true] at hfalse
      exact ⟨j, hij, by simpa using hfalse⟩
    · rintro ⟨j, hij, hlt⟩
      refine ⟨testX (rawK x) j.val,
        List.mem_map.mpr ⟨j.val, (hsucc _).mpr ⟨j, hij, rfl⟩, rfl⟩, ?_⟩
      rw [htest, hown, Bool.xor_true]
      simpa using hlt

end ParityGame

end ParityGames
