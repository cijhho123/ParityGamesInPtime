import ParityGames.Determinacy

/-!
# The sign oracle

A price vector `p` is turned into a point `x` of the stopping game, anchored at the
start vertex `a` by `x a = 1/2`. The reply to "coordinate `i` at prices `p`" is the sign
of `T_i(x) - x_i`, where `T` is the Bellman operator. Only the edges out of `i` are read.

`answer_true` and `answer_false` say that these replies are exactly what the extremal
sign oracle of the OpenAI development requires, for hidden integer costs obtained by
rounding the (unknown) value vector.
-/

namespace ParityGames

namespace ParityGame

variable {N : ℕ} (G : ParityGame N) {v : Fin N → ℝ}

/-- The cost bound given to the price search: `4 / (smallest stopping probability)`. -/
def bigR (N d : ℕ) : ℕ := 4 * (8 * N) ^ d

/-- The point of the stopping game described by a price vector. It is `1/2` at the anchor. -/
def point (d : ℕ) (a : Fin N) (prices : Fin N → ℚ) (j : Fin N) : ℚ :=
  1 / 2 + (prices j - prices a) / (bigR N d : ℚ)

/-- The reply of the oracle: does the Bellman operator increase coordinate `i`? -/
def answer (d : ℕ) (a i : Fin N) (prices : Fin N → ℚ) : Bool :=
  if G.even i = true then
    decide (∃ j, G.edge i j = true ∧ point d a prices i < G.stepQ i (point d a prices j))
  else
    decide (∀ j, G.edge i j = true → point d a prices i < G.stepQ i (point d a prices j))

theorem bigR_pos (hN : 0 < N) (d : ℕ) : 0 < bigR N d := by
  unfold bigR
  positivity

theorem four_le_bigR_mul_stop (hN : 0 < N) {d : ℕ} (hd : ∀ i, G.prio i < d) (i : Fin N) :
    (4 : ℝ) ≤ (bigR N d : ℝ) * (G.stop i : ℝ) := by
  have h8 : (8 * (N : ℚ)) * t N = 1 := by
    have := t_mul hN
    linarith
  have h1 : t N ^ d ≤ G.stop i :=
    pow_le_pow_of_le_one (t_pos hN).le (t_le_one hN) (hd i)
  have h2 : (8 * (N : ℚ)) ^ d * t N ^ d = 1 := by rw [← mul_pow, h8, one_pow]
  have h3 : (0 : ℚ) ≤ (8 * (N : ℚ)) ^ d := by positivity
  have h4 : (4 : ℚ) ≤ (bigR N d : ℚ) * G.stop i := by
    have := mul_le_mul_of_nonneg_left h1 h3
    simp only [bigR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact_mod_cast h4

/-- Real-number core, case "the point is below the value at the anchor". -/
theorem lt_step_of_below (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) (ι : ℝ)
    (hι : 4 * ι ≤ (G.stop i : ℝ))
    (hfar : 1 / 4 - ι < v i - x i) (hmax : ∀ j, v j - x j < v i - x i + ι)
    (j : Fin N) (hj : v i ≤ G.stepR i (v j)) : x i < G.stepR i (x j) := by
  have hS1 : (G.stop i : ℝ) ≤ 1 := by exact_mod_cast G.stop_le_one hN i
  have hS0 : 0 < (G.stop i : ℝ) := by exact_mod_cast G.stop_pos hN i
  have h1 : 0 ≤ (1 - (G.stop i : ℝ)) * (x j - v j + (v i - x i) + ι) :=
    mul_nonneg (by linarith) (by linarith [hmax j])
  have h2 : 0 < (G.stop i : ℝ) * (v i - x i - (1 / 4 - ι)) := mul_pos hS0 (by linarith)
  unfold stepR at hj ⊢
  nlinarith

/-- Real-number core, case "the point is above the value at the anchor". -/
theorem step_lt_of_above (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) (ι : ℝ)
    (hι : 4 * ι ≤ (G.stop i : ℝ))
    (hfar : 1 / 4 - ι < x i - v i) (hmax : ∀ j, x j - v j < x i - v i + ι)
    (j : Fin N) (hj : G.stepR i (v j) ≤ v i) : G.stepR i (x j) < x i := by
  have hS1 : (G.stop i : ℝ) ≤ 1 := by exact_mod_cast G.stop_le_one hN i
  have hS0 : 0 < (G.stop i : ℝ) := by exact_mod_cast G.stop_pos hN i
  have h1 : 0 ≤ (1 - (G.stop i : ℝ)) * (v j - x j + (x i - v i) + ι) :=
    mul_nonneg (by linarith) (by linarith [hmax j])
  have h2 : 0 < (G.stop i : ℝ) * (x i - v i - (1 / 4 - ι)) := mul_pos hS0 (by linarith)
  unfold stepR at hj ⊢
  nlinarith

/-- The hidden costs when Even wins. -/
noncomputable def costEven (d : ℕ) (v : Fin N → ℝ) (j : Fin N) : ℕ :=
  ⌊(bigR N d : ℝ) * (1 - v j)⌋₊

/-- The hidden costs when Odd wins. -/
noncomputable def costOdd (d : ℕ) (v : Fin N → ℝ) (j : Fin N) : ℕ :=
  ⌊(bigR N d : ℝ) * v j⌋₊

theorem costEven_le (hv : G.IsValue v) (hN : 0 < N) (d : ℕ) (j : Fin N) :
    costEven d v j ≤ bigR N d := by
  have hR : (0 : ℝ) < bigR N d := by exact_mod_cast bigR_pos hN d
  refine Nat.floor_le_of_le ?_
  nlinarith [hv.nonneg j]

theorem costOdd_le (hv : G.IsValue v) (hN : 0 < N) (d : ℕ) (j : Fin N) :
    costOdd d v j ≤ bigR N d := by
  have hR : (0 : ℝ) < bigR N d := by exact_mod_cast bigR_pos hN d
  refine Nat.floor_le_of_le ?_
  nlinarith [hv.le_one j]

theorem point_cast (d : ℕ) (a : Fin N) (prices : Fin N → ℚ) (j : Fin N) :
    ((point d a prices j : ℚ) : ℝ) =
      1 / 2 + (1 / (bigR N d : ℝ)) * (prices j : ℝ) - (1 / (bigR N d : ℝ)) * (prices a : ℝ) := by
  simp only [point]
  push_cast
  ring

/-- **Consistency, Even side.** If the value at the anchor is at least `3/4`, the reply is
`true` at every coordinate that minimises `cost + price`. -/
theorem answer_true {d : ℕ} (hd : ∀ i, G.prio i < d) (hv : G.IsValue v) (a : Fin N)
    (ha : 3 / 4 ≤ v a) (i : Fin N) (prices : Fin N → ℚ)
    (hmin : ∀ j, (costEven d v i : ℚ) + prices i ≤ (costEven d v j : ℚ) + prices j) :
    G.answer d a i prices = true := by
  have hN : 0 < N := a.pos
  have hR : (0 : ℝ) < bigR N d := by exact_mod_cast bigR_pos hN d
  set ι : ℝ := 1 / (bigR N d : ℝ) with hιdef
  have hι0 : 0 < ι := by positivity
  have hιR : ι * (bigR N d : ℝ) = 1 := by rw [hιdef]; field_simp
  have hι : 4 * ι ≤ (G.stop i : ℝ) := by
    have := mul_le_mul_of_nonneg_left (G.four_le_bigR_mul_stop hN hd i) hι0.le
    nlinarith
  set x : Fin N → ℝ := fun j => ((point d a prices j : ℚ) : ℝ) with hx
  have hxj : ∀ j, x j = 1 / 2 + ι * (prices j : ℝ) - ι * (prices a : ℝ) :=
    fun j => point_cast d a prices j
  -- the two floor inequalities, divided by `R`
  have hup : ∀ j, ι * (costEven d v j : ℝ) ≤ 1 - v j := by
    intro j
    have h0 : (0 : ℝ) ≤ (bigR N d : ℝ) * (1 - v j) := mul_nonneg hR.le (by linarith [hv.le_one j])
    have := mul_le_mul_of_nonneg_left (Nat.floor_le h0) hι0.le
    have e : ι * ((bigR N d : ℝ) * (1 - v j)) = 1 - v j := by rw [← mul_assoc, hιR, one_mul]
    simpa [costEven, e] using this
  have hlo : ∀ j, 1 - v j < ι * (costEven d v j : ℝ) + ι := by
    intro j
    have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((bigR N d : ℝ) * (1 - v j))) hι0
    have e : ι * ((bigR N d : ℝ) * (1 - v j)) = 1 - v j := by rw [← mul_assoc, hιR, one_mul]
    rw [e] at this
    simp only [costEven]
    linarith
  have hminR : ∀ j, ι * (costEven d v i : ℝ) + ι * (prices i : ℝ) ≤
      ι * (costEven d v j : ℝ) + ι * (prices j : ℝ) := by
    intro j
    have h : ((costEven d v i : ℚ) : ℝ) + (prices i : ℝ) ≤
        ((costEven d v j : ℚ) : ℝ) + (prices j : ℝ) := by exact_mod_cast hmin j
    have := mul_le_mul_of_nonneg_left h hι0.le
    simp only [Rat.cast_natCast] at this
    linarith
  have hmax : ∀ j, v j - x j < v i - x i + ι := by
    intro j
    rw [hxj j, hxj i]
    linarith [hup j, hlo i, hminR j]
  have hfar : 1 / 4 - ι < v i - x i := by
    have := hmax a
    rw [hxj a] at this
    linarith
  have key := G.lt_step_of_below hN x i ι hι hfar hmax
  unfold answer
  split_ifs with hi
  · obtain ⟨j, hij, e⟩ := hv.even_eq i hi
    have := key j e.le
    rw [decide_eq_true_iff]
    refine ⟨j, hij, ?_⟩
    have h' : ((point d a prices i : ℚ) : ℝ) < ((G.stepQ i (point d a prices j) : ℚ) : ℝ) := by
      rw [G.stepQ_cast]; exact this
    exact_mod_cast h'
  · rw [decide_eq_true_iff]
    intro j hij
    have := key j (hv.odd_le i j (by simpa using hi) hij)
    have h' : ((point d a prices i : ℚ) : ℝ) < ((G.stepQ i (point d a prices j) : ℚ) : ℝ) := by
      rw [G.stepQ_cast]; exact this
    exact_mod_cast h'

/-- **Consistency, Odd side.** If the value at the anchor is at most `1/4`, the reply is
`false` at every coordinate that minimises `cost - price`. -/
theorem answer_false {d : ℕ} (hd : ∀ i, G.prio i < d) (hv : G.IsValue v) (a : Fin N)
    (ha : v a ≤ 1 / 4) (i : Fin N) (prices : Fin N → ℚ)
    (hmin : ∀ j, (costOdd d v i : ℚ) + -prices i ≤ (costOdd d v j : ℚ) + -prices j) :
    G.answer d a i prices = false := by
  have hN : 0 < N := a.pos
  have hR : (0 : ℝ) < bigR N d := by exact_mod_cast bigR_pos hN d
  set ι : ℝ := 1 / (bigR N d : ℝ) with hιdef
  have hι0 : 0 < ι := by positivity
  have hιR : ι * (bigR N d : ℝ) = 1 := by rw [hιdef]; field_simp
  have hι : 4 * ι ≤ (G.stop i : ℝ) := by
    have := mul_le_mul_of_nonneg_left (G.four_le_bigR_mul_stop hN hd i) hι0.le
    nlinarith
  set x : Fin N → ℝ := fun j => ((point d a prices j : ℚ) : ℝ) with hx
  have hxj : ∀ j, x j = 1 / 2 + ι * (prices j : ℝ) - ι * (prices a : ℝ) :=
    fun j => point_cast d a prices j
  have hup : ∀ j, ι * (costOdd d v j : ℝ) ≤ v j := by
    intro j
    have h0 : (0 : ℝ) ≤ (bigR N d : ℝ) * v j := mul_nonneg hR.le (hv.nonneg j)
    have := mul_le_mul_of_nonneg_left (Nat.floor_le h0) hι0.le
    have e : ι * ((bigR N d : ℝ) * v j) = v j := by rw [← mul_assoc, hιR, one_mul]
    simpa [costOdd, e] using this
  have hlo : ∀ j, v j < ι * (costOdd d v j : ℝ) + ι := by
    intro j
    have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((bigR N d : ℝ) * v j)) hι0
    have e : ι * ((bigR N d : ℝ) * v j) = v j := by rw [← mul_assoc, hιR, one_mul]
    rw [e] at this
    simp only [costOdd]
    linarith
  have hminR : ∀ j, ι * (costOdd d v i : ℝ) - ι * (prices i : ℝ) ≤
      ι * (costOdd d v j : ℝ) - ι * (prices j : ℝ) := by
    intro j
    have h : ((costOdd d v i : ℚ) : ℝ) + -(prices i : ℝ) ≤
        ((costOdd d v j : ℚ) : ℝ) + -(prices j : ℝ) := by exact_mod_cast hmin j
    have := mul_le_mul_of_nonneg_left h hι0.le
    simp only [Rat.cast_natCast] at this
    linarith
  have hmax : ∀ j, x j - v j < x i - v i + ι := by
    intro j
    rw [hxj j, hxj i]
    linarith [hup j, hlo i, hminR j]
  have hfar : 1 / 4 - ι < x i - v i := by
    have := hmax a
    rw [hxj a] at this
    linarith
  have key := G.step_lt_of_above hN x i ι hι hfar hmax
  have cast_lt : ∀ j, G.stepR i (x j) < x i →
      ¬ point d a prices i < G.stepQ i (point d a prices j) := by
    intro j h h'
    have h'' : ((point d a prices i : ℚ) : ℝ) < ((G.stepQ i (point d a prices j) : ℚ) : ℝ) := by
      exact_mod_cast h'
    rw [G.stepQ_cast] at h''
    exact lt_asymm h h''
  unfold answer
  split_ifs with hi
  · rw [decide_eq_false_iff_not]
    rintro ⟨j, hij, h⟩
    exact cast_lt j (key j (hv.even_ge i j hi hij)) h
  · rw [decide_eq_false_iff_not]
    intro h
    obtain ⟨j, hij, e⟩ := hv.odd_eq i (by simpa using hi)
    exact cast_lt j (key j e.ge) (h j hij)

end ParityGame

end ParityGames
