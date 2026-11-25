import ParityGames.Discount

/-!
# The value of the stopping game decides the parity game

`value_dichotomy`: for a value vector `v` of the stopping game and a vertex `a`, either
`3/4 ≤ v a` and Even wins the parity game from `a`, or `v a ≤ 1/4` and Odd wins from `a`.
The winning strategies are positional, so this also proves positional determinacy.
-/

namespace ParityGames

namespace ParityGame

variable {N : ℕ} (G : ParityGame N) {v : Fin N → ℝ}

/-- If the value never goes up in expectation along `ρ`, and the least priority seen
infinitely often is odd, then the value at the start is at most `1/4`. -/
theorem value_le_quarter (hN : 0 < N) (hv : G.IsValue v) (ρ : ℕ → Fin N) (q : ℕ)
    (hq : q % 2 = 1) (hstep : ∀ k, v (ρ k) ≤ G.stepR (ρ k) (v (ρ (k + 1))))
    (hlim : G.LimMinPrio ρ q) : v (ρ 0) ≤ 1 / 4 :=
  G.loss_le_quarter hN v (fun i => (G.reward i : ℝ)) ρ q hv.nonneg
    (fun i => by exact_mod_cast G.reward_le_one i)
    (fun i hi => by simp [reward, hi, hq]) hstep hlim

/-- If the value never goes down in expectation along `ρ`, and the least priority seen
infinitely often is even, then the value at the start is at least `3/4`. -/
theorem three_quarters_le_value (hN : 0 < N) (hv : G.IsValue v) (ρ : ℕ → Fin N) (q : ℕ)
    (hq : q % 2 = 0) (hstep : ∀ k, G.stepR (ρ k) (v (ρ (k + 1))) ≤ v (ρ k))
    (hlim : G.LimMinPrio ρ q) : 3 / 4 ≤ v (ρ 0) := by
  have h := G.loss_le_quarter hN (fun i => 1 - v i) (fun i => 1 - (G.reward i : ℝ)) ρ q
    (fun i => by linarith [hv.le_one i])
    (fun i => by
      have : (0 : ℝ) ≤ (G.reward i : ℝ) := by exact_mod_cast G.reward_nonneg i
      linarith)
    (fun i hi => by simp [reward, hi, hq])
    (fun k => by
      have := hstep k
      unfold stepR at this
      linarith)
    hlim
  linarith

/-- Even's optimal positional strategy in the stopping game. -/
noncomputable def evenOpt (hv : G.IsValue v) : G.Strategy where
  next i := if h : G.even i = true then (hv.even_eq i h).choose else (G.total i).choose
  valid i := by
    split_ifs with h
    · exact (hv.even_eq i h).choose_spec.1
    · exact (G.total i).choose_spec

/-- Odd's optimal positional strategy in the stopping game. -/
noncomputable def oddOpt (hv : G.IsValue v) : G.Strategy where
  next i := if h : G.even i = false then (hv.odd_eq i h).choose else (G.total i).choose
  valid i := by
    split_ifs with h
    · exact (hv.odd_eq i h).choose_spec.1
    · exact (G.total i).choose_spec

theorem evenOpt_eq (hv : G.IsValue v) (i : Fin N) (h : G.even i = true) :
    v i = G.stepR i (v ((G.evenOpt hv).next i)) := by
  simp only [evenOpt, h, dite_true]
  exact (hv.even_eq i h).choose_spec.2

theorem oddOpt_eq (hv : G.IsValue v) (i : Fin N) (h : G.even i = false) :
    v i = G.stepR i (v ((G.oddOpt hv).next i)) := by
  simp only [oddOpt, h, dite_true]
  exact (hv.odd_eq i h).choose_spec.2

theorem evenOpt_step (hv : G.IsValue v) {ρ : ℕ → Fin N} (hplay : G.IsPlay ρ)
    (hcons : G.ConsistentEven (G.evenOpt hv) ρ) (k : ℕ) :
    v (ρ k) ≤ G.stepR (ρ k) (v (ρ (k + 1))) := by
  cases h : G.even (ρ k)
  · exact hv.odd_le _ _ h (hplay k)
  · rw [hcons k h]
    exact (G.evenOpt_eq hv _ h).le

theorem oddOpt_step (hv : G.IsValue v) {ρ : ℕ → Fin N} (hplay : G.IsPlay ρ)
    (hcons : G.ConsistentOdd (G.oddOpt hv) ρ) (k : ℕ) :
    G.stepR (ρ k) (v (ρ (k + 1))) ≤ v (ρ k) := by
  cases h : G.even (ρ k)
  · rw [hcons k h]
    exact (G.oddOpt_eq hv _ h).ge
  · exact hv.even_ge _ _ h (hplay k)

/-- **Separation.** The value of the stopping game is far from `1/2`, and its side
tells who wins the parity game. -/
theorem value_dichotomy (hv : G.IsValue v) (a : Fin N) :
    (3 / 4 ≤ v a ∧ G.EvenWins a) ∨ (v a ≤ 1 / 4 ∧ G.OddWins a) := by
  have hN : 0 < N := a.pos
  set σ := G.evenOpt hv
  set τ := G.oddOpt hv
  obtain ⟨q, hlim⟩ := G.exists_limMinPrio (G.jointPlay σ τ a)
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · left
    have h34 : 3 / 4 ≤ v a :=
      G.three_quarters_le_value hN hv (G.jointPlay σ τ a) q hq
        (G.oddOpt_step hv (G.jointPlay_isPlay σ τ a) (G.jointPlay_consistentOdd σ τ a)) hlim
    refine ⟨h34, σ, fun ρ hplay h0 hcons => ?_⟩
    obtain ⟨q', hlim'⟩ := G.exists_limMinPrio ρ
    rcases Nat.mod_two_eq_zero_or_one q' with hq' | hq'
    · exact ⟨q', hq', hlim'⟩
    · have := G.value_le_quarter hN hv ρ q' hq' (G.evenOpt_step hv hplay hcons) hlim'
      rw [h0] at this
      linarith
  · right
    have h14 : v a ≤ 1 / 4 :=
      G.value_le_quarter hN hv (G.jointPlay σ τ a) q hq
        (G.evenOpt_step hv (G.jointPlay_isPlay σ τ a) (G.jointPlay_consistentEven σ τ a)) hlim
    refine ⟨h14, τ, fun ρ hplay h0 hcons => ?_⟩
    obtain ⟨q', hlim'⟩ := G.exists_limMinPrio ρ
    rcases Nat.mod_two_eq_zero_or_one q' with hq' | hq'
    · have := G.three_quarters_le_value hN hv ρ q' hq' (G.oddOpt_step hv hplay hcons) hlim'
      rw [h0] at this
      linarith
    · exact ⟨q', hq', hlim'⟩

/-- **Positional determinacy of parity games.** -/
theorem evenWins_or_oddWins (a : Fin N) : G.EvenWins a ∨ G.OddWins a := by
  obtain ⟨v, hv⟩ := G.exists_isValue a.pos
  rcases G.value_dichotomy hv a with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem evenWins_iff_not_oddWins (a : Fin N) : G.EvenWins a ↔ ¬ G.OddWins a :=
  ⟨fun h h' => G.not_evenWins_and_oddWins a ⟨h, h'⟩,
   fun h => (G.evenWins_or_oddWins a).resolve_right h⟩

theorem evenWins_iff_value (hv : G.IsValue v) (a : Fin N) : G.EvenWins a ↔ 3 / 4 ≤ v a := by
  constructor
  · intro h
    rcases G.value_dichotomy hv a with h' | h'
    · exact h'.1
    · exact absurd ⟨h, h'.2⟩ (G.not_evenWins_and_oddWins a)
  · intro h
    rcases G.value_dichotomy hv a with h' | h'
    · exact h'.2
    · linarith [h'.1]

theorem oddWins_iff_value (hv : G.IsValue v) (a : Fin N) : G.OddWins a ↔ v a ≤ 1 / 4 := by
  constructor
  · intro h
    rcases G.value_dichotomy hv a with h' | h'
    · exact absurd ⟨h'.2, h⟩ (G.not_evenWins_and_oddWins a)
    · exact h'.1
  · intro h
    rcases G.value_dichotomy hv a with h' | h'
    · linarith [h'.1]
    · exact h'.2

end ParityGame

end ParityGames
