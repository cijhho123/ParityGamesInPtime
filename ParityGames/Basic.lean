import Mathlib

/-!
# Parity games

Definitions only use plain mathematics: a finite graph, an owner and a priority for
each vertex, infinite plays, and the min-parity winning condition.
-/

namespace ParityGames

/-- A parity game on the vertex set `Fin N`.

* Even owns the vertices `v` with `even v = true`, Odd owns the other ones.
* `prio v` is the priority of `v`.
* `edge v w = true` means that there is a move from `v` to `w`. Every vertex has a move. -/
structure ParityGame (N : ℕ) where
  even : Fin N → Bool
  prio : Fin N → ℕ
  edge : Fin N → Fin N → Bool
  total : ∀ v, ∃ w, edge v w = true

namespace ParityGame

variable {N : ℕ} (G : ParityGame N)

/-- An infinite play: a sequence of vertices that follows the edges. -/
def IsPlay (ρ : ℕ → Fin N) : Prop := ∀ k, G.edge (ρ k) (ρ (k + 1)) = true

/-- `q` is the least priority that `ρ` visits infinitely often. -/
def LimMinPrio (ρ : ℕ → Fin N) (q : ℕ) : Prop :=
  (∀ K, ∃ k, K ≤ k ∧ G.prio (ρ k) = q) ∧ ∃ K, ∀ k, K ≤ k → q ≤ G.prio (ρ k)

/-- Even wins a play when the least priority seen infinitely often is even. -/
def EvenWinsPlay (ρ : ℕ → Fin N) : Prop := ∃ q, q % 2 = 0 ∧ G.LimMinPrio ρ q

/-- Odd wins a play when the least priority seen infinitely often is odd. -/
def OddWinsPlay (ρ : ℕ → Fin N) : Prop := ∃ q, q % 2 = 1 ∧ G.LimMinPrio ρ q

theorem LimMinPrio.unique {ρ : ℕ → Fin N} {q q' : ℕ} (h : G.LimMinPrio ρ q)
    (h' : G.LimMinPrio ρ q') : q = q' := by
  obtain ⟨K, hK⟩ := h.2
  obtain ⟨K', hK'⟩ := h'.2
  obtain ⟨k, hk, e⟩ := h.1 K'
  obtain ⟨k', hk', e'⟩ := h'.1 K
  have h1 := hK' k hk
  have h2 := hK k' hk'
  omega

private theorem eventually_ge (ρ : ℕ → Fin N) :
    ∀ q, (∀ p, p < q → ¬ ∀ K, ∃ k, K ≤ k ∧ G.prio (ρ k) = p) →
      ∃ K, ∀ k, K ≤ k → q ≤ G.prio (ρ k)
  | 0, _ => ⟨0, fun _ _ => Nat.zero_le _⟩
  | q + 1, h => by
    obtain ⟨K, hK⟩ := eventually_ge ρ q (fun p hp => h p (by omega))
    have hq := h q (by omega)
    push Not at hq
    obtain ⟨K', hK'⟩ := hq
    refine ⟨max K K', fun k hk => ?_⟩
    have h1 := hK k (le_trans (le_max_left _ _) hk)
    have h2 := hK' k (le_trans (le_max_right _ _) hk)
    omega

/-- Every infinite sequence of vertices has a least priority seen infinitely often. -/
theorem exists_limMinPrio (ρ : ℕ → Fin N) : ∃ q, G.LimMinPrio ρ q := by
  classical
  have hex : ∃ p, ∀ K, ∃ k, K ≤ k ∧ G.prio (ρ k) = p := by
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber ρ
    refine ⟨G.prio y, fun K => ?_⟩
    have hy' : (ρ ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
    obtain ⟨k, hk, hKk⟩ := hy'.exists_gt K
    exact ⟨k, hKk.le, by rw [show ρ k = y from hk]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  exact eventually_ge G ρ _ (fun p hp => Nat.find_min hex hp)

/-- A play is won by exactly one player. -/
theorem evenWinsPlay_or_oddWinsPlay (ρ : ℕ → Fin N) : G.EvenWinsPlay ρ ∨ G.OddWinsPlay ρ := by
  obtain ⟨q, hq⟩ := G.exists_limMinPrio ρ
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · exact Or.inl ⟨q, h, hq⟩
  · exact Or.inr ⟨q, h, hq⟩

theorem not_evenWinsPlay_and_oddWinsPlay (ρ : ℕ → Fin N) :
    ¬ (G.EvenWinsPlay ρ ∧ G.OddWinsPlay ρ) := by
  rintro ⟨⟨q, hq, h⟩, ⟨q', hq', h'⟩⟩
  have := LimMinPrio.unique G h h'
  omega

/-! ## Positional strategies -/

/-- A positional strategy picks one outgoing edge at every vertex.
A player only uses it at the vertices they own. -/
structure Strategy where
  next : Fin N → Fin N
  valid : ∀ v, G.edge v (next v) = true

/-- The play follows `σ` at every vertex of Even. -/
def ConsistentEven (σ : G.Strategy) (ρ : ℕ → Fin N) : Prop :=
  ∀ k, G.even (ρ k) = true → ρ (k + 1) = σ.next (ρ k)

/-- The play follows `τ` at every vertex of Odd. -/
def ConsistentOdd (τ : G.Strategy) (ρ : ℕ → Fin N) : Prop :=
  ∀ k, G.even (ρ k) = false → ρ (k + 1) = τ.next (ρ k)

/-- Even wins from `a`: some positional strategy of Even wins every play from `a`
that follows it, whatever Odd does. -/
def EvenWins (a : Fin N) : Prop :=
  ∃ σ : G.Strategy, ∀ ρ, G.IsPlay ρ → ρ 0 = a → G.ConsistentEven σ ρ → G.EvenWinsPlay ρ

/-- Odd wins from `a`: some positional strategy of Odd wins every play from `a`
that follows it, whatever Even does. -/
def OddWins (a : Fin N) : Prop :=
  ∃ τ : G.Strategy, ∀ ρ, G.IsPlay ρ → ρ 0 = a → G.ConsistentOdd τ ρ → G.OddWinsPlay ρ

/-- The unique play from `a` in which Even follows `σ` and Odd follows `τ`. -/
def jointPlay (σ τ : G.Strategy) (a : Fin N) (k : ℕ) : Fin N :=
  (fun v => if G.even v = true then σ.next v else τ.next v)^[k] a

theorem jointPlay_zero (σ τ : G.Strategy) (a : Fin N) : G.jointPlay σ τ a 0 = a := rfl

theorem jointPlay_succ (σ τ : G.Strategy) (a : Fin N) (k : ℕ) :
    G.jointPlay σ τ a (k + 1) =
      if G.even (G.jointPlay σ τ a k) = true then σ.next (G.jointPlay σ τ a k)
      else τ.next (G.jointPlay σ τ a k) :=
  Function.iterate_succ_apply' _ k a

theorem jointPlay_isPlay (σ τ : G.Strategy) (a : Fin N) : G.IsPlay (G.jointPlay σ τ a) := by
  intro k
  rw [jointPlay_succ]
  split_ifs
  · exact σ.valid _
  · exact τ.valid _

theorem jointPlay_consistentEven (σ τ : G.Strategy) (a : Fin N) :
    G.ConsistentEven σ (G.jointPlay σ τ a) := by
  intro k hk
  rw [jointPlay_succ]
  simp [hk]

theorem jointPlay_consistentOdd (σ τ : G.Strategy) (a : Fin N) :
    G.ConsistentOdd τ (G.jointPlay σ τ a) := by
  intro k hk
  rw [jointPlay_succ]
  simp [hk]

/-- The two players cannot both win from the same vertex. -/
theorem not_evenWins_and_oddWins (a : Fin N) : ¬ (G.EvenWins a ∧ G.OddWins a) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  exact G.not_evenWinsPlay_and_oddWinsPlay (G.jointPlay σ τ a)
    ⟨hσ _ (G.jointPlay_isPlay σ τ a) rfl (G.jointPlay_consistentEven σ τ a),
     hτ _ (G.jointPlay_isPlay σ τ a) rfl (G.jointPlay_consistentOdd σ τ a)⟩

end ParityGame

end ParityGames
