import ParityGames.Basic

/-!
# The stopping game of a parity game

At a vertex of priority `q` the play stops with probability `t ^ (q + 1)`, where
`t = 1 / (8 N)`. On stopping, Even gets `1` if `q` is even and `0` otherwise.
Small priorities stop much more often than large ones, so the least priority seen
infinitely often decides the payoff, up to an error of `1/4`.

The main result is `exists_value`: there is a value vector `v` such that, from every
vertex `a`, either `3/4 ≤ v a` and Even wins the parity game, or `v a ≤ 1/4` and Odd wins.
This also proves positional determinacy of parity games.
-/

namespace ParityGames

namespace ParityGame

variable {N : ℕ} (G : ParityGame N)

/-- The base stopping probability `1 / (8 N)`. -/
def t (N : ℕ) : ℚ := 1 / (8 * N)

/-- The stopping probability at a vertex. -/
def stop (v : Fin N) : ℚ := t N ^ (G.prio v + 1)

/-- The payoff on stopping at a vertex. -/
def reward (v : Fin N) : ℚ := if G.prio v % 2 = 0 then 1 else 0

/-- Value of vertex `i` when the next vertex has value `y` (rational version). -/
def stepQ (i : Fin N) (y : ℚ) : ℚ := G.stop i * G.reward i + (1 - G.stop i) * y

/-- Value of vertex `i` when the next vertex has value `y` (real version). -/
noncomputable def stepR (i : Fin N) (y : ℝ) : ℝ :=
  (G.stop i : ℝ) * (G.reward i : ℝ) + (1 - (G.stop i : ℝ)) * y

theorem stepQ_cast (i : Fin N) (y : ℚ) : ((G.stepQ i y : ℚ) : ℝ) = G.stepR i (y : ℝ) := by
  simp [stepQ, stepR]

theorem t_pos (hN : 0 < N) : 0 < t N := by
  have : (0 : ℚ) < N := by exact_mod_cast hN
  unfold t
  positivity

theorem t_mul (hN : 0 < N) : t N * N = 1 / 8 := by
  have : (0 : ℚ) < N := by exact_mod_cast hN
  unfold t
  field_simp

theorem t_le_one (hN : 0 < N) : t N ≤ 1 := by
  have h1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have h2 := t_mul hN
  have h3 := t_pos hN
  nlinarith

theorem stop_pos (hN : 0 < N) (i : Fin N) : 0 < G.stop i := pow_pos (t_pos hN) _

theorem stop_le_t (hN : 0 < N) (i : Fin N) : G.stop i ≤ t N :=
  pow_le_of_le_one (t_pos hN).le (t_le_one hN) (by omega)

theorem stop_le_one (hN : 0 < N) (i : Fin N) : G.stop i ≤ 1 :=
  (G.stop_le_t hN i).trans (t_le_one hN)

theorem reward_nonneg (i : Fin N) : 0 ≤ G.reward i := by
  unfold reward; split_ifs <;> norm_num

theorem reward_le_one (i : Fin N) : G.reward i ≤ 1 := by
  unfold reward; split_ifs <;> norm_num

/-! ## A potential bound along a play -/

/-- If `w` drops by at most `ε` at each of `m` steps along `ρ`, and these steps stay
inside a set `S` of vertices, then the total drop is at most `ε * |S|`.
Repeated vertices do not count twice, because `w` only depends on the vertex. -/
theorem segment_bound (w : Fin N → ℝ) (ρ : ℕ → Fin N) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (m a : ℕ) (S : Finset (Fin N)), (∀ k, k < m → ρ (a + k) ∈ S) →
      (∀ k, k < m → w (ρ (a + k)) ≤ ε + w (ρ (a + k + 1))) →
      w (ρ a) ≤ w (ρ (a + m)) + ε * S.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a S hS hstep
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : 0 ≤ ε * (S.card : ℝ) := by positivity
      simpa using this
    · by_cases hrep : ∃ k, 0 < k ∧ k < m ∧ ρ (a + k) = ρ a
      · obtain ⟨k, hk0, hkm, hk⟩ := hrep
        have h := ih (m - k) (by omega) (a + k) S
          (fun j hj => by
            have := hS (k + j) (by omega)
            rwa [← add_assoc] at this)
          (fun j hj => by
            have := hstep (k + j) (by omega)
            rwa [← add_assoc] at this)
        rw [hk, show a + k + (m - k) = a + m by omega] at h
        exact h
      · push Not at hrep
        have hxS : ρ a ∈ S := by simpa using hS 0 hm
        have h1 := ih (m - 1) (by omega) (a + 1) (S.erase (ρ a))
          (fun j hj => by
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · have := hrep (1 + j) (by omega) (by omega)
              rwa [← add_assoc] at this
            · have := hS (1 + j) (by omega)
              rwa [← add_assoc] at this)
          (fun j hj => by
            have := hstep (1 + j) (by omega)
            rwa [← add_assoc] at this)
        rw [show a + 1 + (m - 1) = a + m by omega] at h1
        have h0 := hstep 0 hm
        simp only [add_zero] at h0
        have hc : ((S.erase (ρ a)).card : ℝ) + 1 = S.card := by
          exact_mod_cast Finset.card_erase_add_one hxS
        have hmul : ε * (S.card : ℝ) = ε * ((S.erase (ρ a)).card : ℝ) + ε := by
          rw [← hc]; ring
        linarith

/-- The key estimate. Let `w ≥ 0` be a vector on the vertices and `ρ` a sequence along
which `w (ρ k) ≤ stop * c + (1 - stop) * w (ρ (k+1))`, where `c ∈ [0,1]` vanishes on the
vertices of priority `q`. If `q` is the least priority seen infinitely often,
then `w (ρ 0) ≤ 1/4`. -/
theorem loss_le_quarter (hN : 0 < N) (w c : Fin N → ℝ) (ρ : ℕ → Fin N) (q : ℕ)
    (hw0 : ∀ i, 0 ≤ w i) (hc1 : ∀ i, c i ≤ 1)
    (hcq : ∀ i, G.prio i = q → c i = 0)
    (hstep : ∀ k, w (ρ k) ≤
      (G.stop (ρ k) : ℝ) * c (ρ k) + (1 - (G.stop (ρ k) : ℝ)) * w (ρ (k + 1)))
    (hlim : G.LimMinPrio ρ q) : w (ρ 0) ≤ 1 / 4 := by
  classical
  obtain ⟨hinf, K, hK⟩ := hlim
  set τ : ℝ := ((t N : ℚ) : ℝ) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; exact_mod_cast t_pos hN
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact_mod_cast t_le_one hN
  have hτN : τ * N = 1 / 8 := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (t_mul hN)
    push_cast at h
    rw [hτ]
    linarith
  have hS : ∀ i, (G.stop i : ℝ) = τ ^ (G.prio i + 1) := fun i => by simp [stop, hτ]
  have hS0 : ∀ i, 0 < (G.stop i : ℝ) := fun i => by exact_mod_cast G.stop_pos hN i
  have hSle : ∀ i, (G.stop i : ℝ) ≤ τ := fun i => by rw [hτ]; exact_mod_cast G.stop_le_t hN i
  have hdrop : ∀ k, (1 - (G.stop (ρ k) : ℝ)) * w (ρ (k + 1)) ≤ w (ρ (k + 1)) := by
    intro k
    nlinarith [hS0 (ρ k), hw0 (ρ (k + 1))]
  -- before time `K` each step costs at most `τ`
  have hpre : ∀ k, w (ρ k) ≤ τ + w (ρ (k + 1)) := by
    intro k
    have h1 : (G.stop (ρ k) : ℝ) * c (ρ k) ≤ τ :=
      calc (G.stop (ρ k) : ℝ) * c (ρ k) ≤ (G.stop (ρ k) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hc1 _) (hS0 _).le
        _ ≤ τ := by simpa using hSle (ρ k)
    linarith [hstep k, hdrop k]
  have hA : w (ρ 0) ≤ w (ρ K) + τ * N := by
    have := segment_bound w ρ τ hτ0.le K 0 Finset.univ (by simp)
      (fun k _ => by simpa using hpre k)
    simpa using this
  -- after time `K` each step costs at most `τ ^ (q + 2)`
  have hε0 : 0 ≤ τ ^ (q + 2) := by positivity
  have htail : ∀ k, K ≤ k → w (ρ k) ≤ τ ^ (q + 2) + w (ρ (k + 1)) := by
    intro k hk
    have h1 : (G.stop (ρ k) : ℝ) * c (ρ k) ≤ τ ^ (q + 2) := by
      rcases Nat.eq_or_lt_of_le (hK k hk) with e | e
      · rw [hcq _ e.symm, mul_zero]; exact hε0
      · calc (G.stop (ρ k) : ℝ) * c (ρ k) ≤ (G.stop (ρ k) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (hc1 _) (hS0 _).le
          _ = τ ^ (G.prio (ρ k) + 1) := by rw [mul_one, hS]
          _ ≤ τ ^ (q + 2) := pow_le_pow_of_le_one hτ0.le hτ1 (by omega)
    linarith [hstep k, hdrop k]
  -- a vertex of largest `w` among those seen after time `K`
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x => ∃ k, K ≤ k ∧ ρ k = x) w
    ⟨ρ K, by simpa using ⟨K, le_rfl, rfl⟩⟩
  obtain ⟨k1, hk1, rfl⟩ : ∃ k, K ≤ k ∧ ρ k = x := by simpa using hx
  have hM : ∀ k, K ≤ k → w (ρ k) ≤ w (ρ k1) := fun k hk =>
    hmax _ (by simpa using ⟨k, hk, rfl⟩)
  -- go from there to the next visit of priority `q`
  obtain ⟨k2, hk2, hq2⟩ := hinf k1
  have hseg := segment_bound w ρ (τ ^ (q + 2)) hε0 (k2 - k1) k1 Finset.univ (by simp)
    (fun k _ => htail _ (by omega))
  rw [show k1 + (k2 - k1) = k2 by omega] at hseg
  simp only [Finset.card_univ, Fintype.card_fin] at hseg
  have h2 := hstep k2
  rw [hcq _ hq2, mul_zero, zero_add, hS, hq2] at h2
  have hpow1 : τ ^ (q + 1) ≤ 1 := pow_le_one₀ hτ0.le hτ1
  have h3 : (1 - τ ^ (q + 1)) * w (ρ (k2 + 1)) ≤ (1 - τ ^ (q + 1)) * w (ρ k1) :=
    mul_le_mul_of_nonneg_left (hM _ (by omega)) (by linarith)
  have hpow : τ ^ (q + 2) * (N : ℝ) = τ ^ (q + 1) * (1 / 8) := by
    rw [← hτN]; ring
  have hM' : τ ^ (q + 1) * w (ρ k1) ≤ τ ^ (q + 1) * (1 / 8) := by
    rw [← hpow]; linarith
  have hM8 : w (ρ k1) ≤ 1 / 8 := le_of_mul_le_mul_left hM' (by positivity)
  have := hM K le_rfl
  linarith

/-! ## Bellman solutions -/

/-- A solution of the optimality equations of the stopping game, with values in `[0,1]`. -/
structure IsValue (v : Fin N → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ v i
  le_one : ∀ i, v i ≤ 1
  even_ge : ∀ i j, G.even i = true → G.edge i j = true → G.stepR i (v j) ≤ v i
  even_eq : ∀ i, G.even i = true → ∃ j, G.edge i j = true ∧ v i = G.stepR i (v j)
  odd_le : ∀ i j, G.even i = false → G.edge i j = true → v i ≤ G.stepR i (v j)
  odd_eq : ∀ i, G.even i = false → ∃ j, G.edge i j = true ∧ v i = G.stepR i (v j)

/-- The successors of a vertex. -/
def succs (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun j => G.edge i j = true

theorem mem_succs {i j : Fin N} : j ∈ G.succs i ↔ G.edge i j = true := by simp [succs]

theorem succs_nonempty (i : Fin N) : (G.succs i).Nonempty :=
  let ⟨w, hw⟩ := G.total i
  ⟨w, G.mem_succs.mpr hw⟩

/-- The Bellman operator: Even maximises, Odd minimises. -/
noncomputable def bellman (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  if G.even i = true then (G.succs i).sup' (G.succs_nonempty i) fun j => G.stepR i (x j)
  else (G.succs i).inf' (G.succs_nonempty i) fun j => G.stepR i (x j)

theorem bellman_le (hN : 0 < N) (x y : Fin N → ℝ) (D : ℝ) (h : ∀ j, x j ≤ y j + D)
    (i : Fin N) : G.bellman x i ≤ G.bellman y i + (1 - (G.stop i : ℝ)) * D := by
  have hS1 : (G.stop i : ℝ) ≤ 1 := by exact_mod_cast G.stop_le_one hN i
  have hj : ∀ j, G.stepR i (x j) ≤ G.stepR i (y j) + (1 - (G.stop i : ℝ)) * D := by
    intro j
    have := mul_le_mul_of_nonneg_left (h j) (by linarith : (0 : ℝ) ≤ 1 - (G.stop i : ℝ))
    unfold stepR
    linarith
  unfold bellman
  split_ifs
  · exact Finset.sup'_le _ _ fun j hj' =>
      (hj j).trans (by gcongr; exact Finset.le_sup' (fun j => G.stepR i (y j)) hj')
  · rw [← sub_le_iff_le_add]
    exact Finset.le_inf' _ _ fun j hj' => by
      rw [sub_le_iff_le_add]
      exact (Finset.inf'_le (fun j => G.stepR i (x j)) hj').trans (hj j)

/-- The stopping game has a value vector. -/
theorem exists_isValue (hN : 0 < N) : ∃ v : Fin N → ℝ, G.IsValue v := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- a uniform lower bound on the stopping probabilities
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun i => (G.stop i : ℝ))
    Finset.univ_nonempty
  set g : ℝ := (G.stop m : ℝ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast G.stop_pos hN m
  have hg1 : g ≤ 1 := by rw [hg]; exact_mod_cast G.stop_le_one hN m
  have hgle : ∀ i, g ≤ (G.stop i : ℝ) := fun i => hm i (Finset.mem_univ i)
  have hK0 : (0 : ℝ) ≤ 1 - g := by linarith
  have hcontr : ContractingWith (Real.toNNReal (1 - g)) G.bellman := by
    refine ⟨by rw [Real.toNNReal_lt_one]; linarith, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.coe_toNNReal _ hK0]
    have hD : 0 ≤ dist x y := dist_nonneg
    refine (dist_pi_le_iff (mul_nonneg hK0 hD)).mpr fun i => ?_
    have hxy : ∀ j, x j ≤ y j + dist x y := fun j => by
      have := dist_le_pi_dist x y j
      rw [Real.dist_eq] at this
      linarith [le_abs_self (x j - y j)]
    have hyx : ∀ j, y j ≤ x j + dist x y := fun j => by
      have := dist_le_pi_dist x y j
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (x j - y j)]
    have h1 := G.bellman_le hN x y _ hxy i
    have h2 := G.bellman_le hN y x _ hyx i
    have h3 : (1 - (G.stop i : ℝ)) * dist x y ≤ (1 - g) * dist x y :=
      mul_le_mul_of_nonneg_right (by linarith [hgle i]) hD
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  obtain ⟨v, hv⟩ : ∃ v, G.bellman v = v := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  -- the optimality equations
  have even_ge : ∀ i j, G.even i = true → G.edge i j = true → G.stepR i (v j) ≤ v i := by
    intro i j hi hij
    have := congrFun hv i
    simp only [bellman, hi, ↓reduceIte] at this
    rw [← this]
    exact Finset.le_sup' (fun j => G.stepR i (v j)) (G.mem_succs.mpr hij)
  have even_eq : ∀ i, G.even i = true → ∃ j, G.edge i j = true ∧ v i = G.stepR i (v j) := by
    intro i hi
    have := congrFun hv i
    simp only [bellman, hi, ↓reduceIte] at this
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' (G.succs_nonempty i) fun j => G.stepR i (v j)
    exact ⟨j, G.mem_succs.mp hj, by rw [← this, e]⟩
  have odd_le : ∀ i j, G.even i = false → G.edge i j = true → v i ≤ G.stepR i (v j) := by
    intro i j hi hij
    have := congrFun hv i
    simp only [bellman, hi, Bool.false_eq_true, ↓reduceIte] at this
    rw [← this]
    exact Finset.inf'_le (fun j => G.stepR i (v j)) (G.mem_succs.mpr hij)
  have odd_eq : ∀ i, G.even i = false → ∃ j, G.edge i j = true ∧ v i = G.stepR i (v j) := by
    intro i hi
    have := congrFun hv i
    simp only [bellman, hi, Bool.false_eq_true, ↓reduceIte] at this
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf' (G.succs_nonempty i) fun j => G.stepR i (v j)
    exact ⟨j, G.mem_succs.mp hj, by rw [← this, e]⟩
  have some_eq : ∀ i, ∃ j, v i = G.stepR i (v j) := by
    intro i
    cases hi : G.even i
    · obtain ⟨j, -, e⟩ := odd_eq i hi; exact ⟨j, e⟩
    · obtain ⟨j, -, e⟩ := even_eq i hi; exact ⟨j, e⟩
  have hS0 : ∀ i, 0 < (G.stop i : ℝ) := fun i => by exact_mod_cast G.stop_pos hN i
  have hS1 : ∀ i, (G.stop i : ℝ) ≤ 1 := fun i => by exact_mod_cast G.stop_le_one hN i
  have hr0 : ∀ i, 0 ≤ (G.reward i : ℝ) := fun i => by exact_mod_cast G.reward_nonneg i
  have hr1 : ∀ i, (G.reward i : ℝ) ≤ 1 := fun i => by exact_mod_cast G.reward_le_one i
  -- the values lie in `[0,1]`: look at a largest and at a smallest one
  have le_one : ∀ i, v i ≤ 1 := by
    obtain ⟨i0, hi0⟩ := Finite.exists_max v
    obtain ⟨j, e⟩ := some_eq i0
    have h1 : (1 - (G.stop i0 : ℝ)) * v j ≤ (1 - (G.stop i0 : ℝ)) * v i0 :=
      mul_le_mul_of_nonneg_left (hi0 j) (by linarith [hS1 i0])
    have h2 : (G.stop i0 : ℝ) * (G.reward i0 : ℝ) ≤ (G.stop i0 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hr1 i0) (hS0 i0).le
    have h3 : (G.stop i0 : ℝ) * v i0 ≤ (G.stop i0 : ℝ) * 1 := by
      unfold stepR at e; linarith
    have h4 : v i0 ≤ 1 := le_of_mul_le_mul_left h3 (hS0 i0)
    exact fun i => (hi0 i).trans h4
  have nonneg : ∀ i, 0 ≤ v i := by
    obtain ⟨i0, hi0⟩ := Finite.exists_min v
    obtain ⟨j, e⟩ := some_eq i0
    have h1 : (1 - (G.stop i0 : ℝ)) * v i0 ≤ (1 - (G.stop i0 : ℝ)) * v j :=
      mul_le_mul_of_nonneg_left (hi0 j) (by linarith [hS1 i0])
    have h2 : 0 ≤ (G.stop i0 : ℝ) * (G.reward i0 : ℝ) := mul_nonneg (hS0 i0).le (hr0 i0)
    have h3 : (G.stop i0 : ℝ) * 0 ≤ (G.stop i0 : ℝ) * v i0 := by
      unfold stepR at e; linarith
    have h4 : 0 ≤ v i0 := le_of_mul_le_mul_left h3 (hS0 i0)
    exact fun i => h4.trans (hi0 i)
  exact ⟨v, ⟨nonneg, le_one, even_ge, even_eq, odd_le, odd_eq⟩⟩

end ParityGame

end ParityGames
