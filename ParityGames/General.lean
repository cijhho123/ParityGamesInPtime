import ParityGames.Determinacy

/-!
# History-dependent strategies

`EvenWins` and `OddWins` are stated with positional strategies. This file shows that
nothing changes if the players may use the whole history: a player wins with a
history-dependent strategy if and only if they win with a positional one.
-/

namespace ParityGames

namespace ParityGame

variable {N : ℕ} (G : ParityGame N)

/-- The history of a play at time `k`, most recent vertex first. -/
def history (ρ : ℕ → Fin N) : ℕ → List (Fin N)
  | 0 => [ρ 0]
  | k + 1 => ρ (k + 1) :: history ρ k

theorem history_eq_cons (ρ : ℕ → Fin N) (k : ℕ) : ∃ h, history ρ k = ρ k :: h := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨history ρ k, rfl⟩

/-- A general strategy reads the whole history and picks an edge out of the last vertex. -/
structure GenStrategy where
  next : List (Fin N) → Fin N
  valid : ∀ v h, G.edge v (next (v :: h)) = true

def GenConsistentEven (s : G.GenStrategy) (ρ : ℕ → Fin N) : Prop :=
  ∀ k, G.even (ρ k) = true → ρ (k + 1) = s.next (history ρ k)

def GenConsistentOdd (s : G.GenStrategy) (ρ : ℕ → Fin N) : Prop :=
  ∀ k, G.even (ρ k) = false → ρ (k + 1) = s.next (history ρ k)

/-- Even wins from `a` with some history-dependent strategy. -/
def EvenWinsGen (a : Fin N) : Prop :=
  ∃ s : G.GenStrategy, ∀ ρ, G.IsPlay ρ → ρ 0 = a → G.GenConsistentEven s ρ → G.EvenWinsPlay ρ

/-- Odd wins from `a` with some history-dependent strategy. -/
def OddWinsGen (a : Fin N) : Prop :=
  ∃ s : G.GenStrategy, ∀ ρ, G.IsPlay ρ → ρ 0 = a → G.GenConsistentOdd s ρ → G.OddWinsPlay ρ

/-- A positional strategy seen as a general one. -/
def Strategy.toGen {G : ParityGame N} (σ : G.Strategy) (a : Fin N) : G.GenStrategy where
  next
    | [] => a
    | v :: _ => σ.next v
  valid v _ := σ.valid v

theorem EvenWins.gen {a : Fin N} (h : G.EvenWins a) : G.EvenWinsGen a := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.toGen a, fun ρ hplay h0 hcons => hσ ρ hplay h0 fun k hk => ?_⟩
  obtain ⟨h, e⟩ := history_eq_cons ρ k
  rw [hcons k hk, e]
  rfl

theorem OddWins.gen {a : Fin N} (h : G.OddWins a) : G.OddWinsGen a := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ.toGen a, fun ρ hplay h0 hcons => hτ ρ hplay h0 fun k hk => ?_⟩
  obtain ⟨h, e⟩ := history_eq_cons ρ k
  rw [hcons k hk, e]
  rfl

section joint

variable (s s' : G.GenStrategy) (a : Fin N)

/-- Next vertex when Even follows `s` and Odd follows `s'`. -/
def genNext (h : List (Fin N)) : Fin N :=
  match h with
  | [] => a
  | v :: _ => if G.even v = true then s.next h else s'.next h

/-- Histories of the play where Even follows `s` and Odd follows `s'`. -/
def genHist : ℕ → List (Fin N)
  | 0 => [a]
  | k + 1 => G.genNext s s' a (genHist k) :: genHist k

/-- The play where Even follows `s` and Odd follows `s'`. -/
def genPlay (k : ℕ) : Fin N := (G.genHist s s' a k).headD a

theorem genPlay_zero : G.genPlay s s' a 0 = a := rfl

theorem genHist_eq : ∀ k, G.genHist s s' a k = history (G.genPlay s s' a) k
  | 0 => rfl
  | k + 1 => by
    change G.genNext s s' a (G.genHist s s' a k) :: G.genHist s s' a k =
      G.genPlay s s' a (k + 1) :: history (G.genPlay s s' a) k
    have e : G.genPlay s s' a (k + 1) = G.genNext s s' a (G.genHist s s' a k) := rfl
    rw [e, ← genHist_eq k]

theorem genPlay_succ (k : ℕ) :
    G.genPlay s s' a (k + 1) =
      if G.even (G.genPlay s s' a k) = true then s.next (history (G.genPlay s s' a) k)
      else s'.next (history (G.genPlay s s' a) k) := by
  change G.genNext s s' a (G.genHist s s' a k) = _
  rw [genHist_eq]
  obtain ⟨h, e⟩ := history_eq_cons (G.genPlay s s' a) k
  rw [e]
  rfl

theorem genPlay_isPlay : G.IsPlay (G.genPlay s s' a) := by
  intro k
  rw [genPlay_succ]
  obtain ⟨h, e⟩ := history_eq_cons (G.genPlay s s' a) k
  rw [e]
  split_ifs
  · exact s.valid _ _
  · exact s'.valid _ _

end joint

/-- The two players cannot both win, even with history-dependent strategies. -/
theorem not_evenWinsGen_and_oddWinsGen (a : Fin N) : ¬ (G.EvenWinsGen a ∧ G.OddWinsGen a) := by
  rintro ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
  refine G.not_evenWinsPlay_and_oddWinsPlay (G.genPlay s s' a)
    ⟨hs _ (G.genPlay_isPlay s s' a) rfl fun k hk => ?_,
     hs' _ (G.genPlay_isPlay s s' a) rfl fun k hk => ?_⟩
  · rw [genPlay_succ]; simp [hk]
  · rw [genPlay_succ]; simp [hk]

/-- Positional strategies are enough for Even. -/
theorem evenWins_iff_evenWinsGen (a : Fin N) : G.EvenWins a ↔ G.EvenWinsGen a :=
  ⟨EvenWins.gen G, fun h => (G.evenWins_or_oddWins a).resolve_right fun h' =>
    G.not_evenWinsGen_and_oddWinsGen a ⟨h, OddWins.gen G h'⟩⟩

/-- Positional strategies are enough for Odd. -/
theorem oddWins_iff_oddWinsGen (a : Fin N) : G.OddWins a ↔ G.OddWinsGen a :=
  ⟨OddWins.gen G, fun h => (G.evenWins_or_oddWins a).resolve_left fun h' =>
    G.not_evenWinsGen_and_oddWinsGen a ⟨EvenWins.gen G h', h⟩⟩

end ParityGame

end ParityGames
