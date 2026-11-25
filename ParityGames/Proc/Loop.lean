import ParityGames.Proc.Encode
import ParityGames.Oracle
import OAI.Computability.QuantumFactoring.BitStackSumInjection

/-!
# One step of the oracle-free solver

The price machine of `openai/math` is built from a pure function `dispatch`: it takes the
public input, or a reply together with a saved tape, and returns either the final sign or
the next query word together with a tape. Upstream gives a polynomial-time procedure for
this function.

Here we put the game next to the tape and answer each query ourselves with `replyProc`.
The result is a function `step` on plain data, with a polynomial-time procedure `stepP`.
No oracle is left.
-/

namespace ParityGames

open OAI OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.OracleSpec
open OAI.Optimization.LinearProgramming.PriceGame
open OAI.Optimization.LinearProgramming.PriceGame.Control

/-- What `dispatch` reads: the public input, or a reply and the saved tape. -/
abbrev Event := PublicInput ⊕ (Bool × Tape)

abbrev evCode : Event → Word := Dialogue.inputCode eiPad ecPad

/-- What `dispatch` returns, with the query word decoded. -/
abbrev TAct := Bool ⊕ (QData × Tape)

abbrev tCode : TAct → List Bool := sumCode boolCode (prodCode qCode ecPad)

variable (solver : PublicSolver)

/-- `dispatch`, returning the query as data instead of as a word. -/
def dispatchT (e : Event) : TAct :=
  match observe (solver (startTape e).input) (startTape e).reverseReplies.reverse with
  | .inl v => .inl v.1
  | .inr q => .inr ((q.index.val, List.ofFn q.prices), startTape e)

/-- The typed function has the same output bits as upstream's `dispatch`. -/
theorem actionCode_dispatch (e : Event) :
    Dialogue.actionCode ecPad (Control.dispatch solver e) = tCode (dispatchT solver e) := by
  cases h : observe (solver (startTape e).input) (startTape e).reverseReplies.reverse with
  | inl v =>
    simp [Control.dispatch, observeTape, dispatchT, h, Dialogue.actionCode, sumCode]
  | inr q =>
    simp [Control.dispatch, observeTape, dispatchT, h, Dialogue.actionCode, sumCode, prodCode, pairBits,
      quoteBits_eq_frame, priceQuery, encodeNat, ratsWire]

variable {solver} in
theorem dispatchT_of_inl {e : Event} {b : Bool} (h : Control.dispatch solver e = .inl b) :
    dispatchT solver e = .inl b := by
  cases ho : observe (solver (startTape e).input) (startTape e).reverseReplies.reverse with
  | inl v =>
    simp only [Control.dispatch, observeTape, ho] at h
    simp only [dispatchT, ho]
    exact congrArg Sum.inl (Sum.inl.inj h)
  | inr q => simp [Control.dispatch, observeTape, ho] at h

variable {solver} in
theorem dispatchT_of_inr {e : Event} {w : Word} {carry : Tape}
    (h : Control.dispatch solver e = .inr (w, carry)) :
    carry = startTape e ∧ ∃ q : Query carry.input.goods,
      dispatchT solver e = .inr ((q.index.val, List.ofFn q.prices), carry) ∧
        w = priceQuery q.index q.prices := by
  cases ho : observe (solver (startTape e).input) (startTape e).reverseReplies.reverse with
  | inl v => simp [Control.dispatch, observeTape, ho] at h
  | inr q =>
    simp only [Control.dispatch, observeTape, ho] at h
    obtain ⟨hw, hc⟩ := Prod.mk.inj (Sum.inr.inj h)
    subst hc
    exact ⟨rfl, q, by simp only [dispatchT, ho], hw.symm⟩

/-- A procedure for `dispatch` is also a procedure for its typed version. -/
noncomputable def dispatchTP (dp : Dialogue.ProcedureOf eiPad ecPad (Control.dispatch solver)) :
    Procedure evCode tCode (dispatchT solver) :=
  dp.result (fun e => actionCode_dispatch solver e)

/-! ## The state of the loop -/

/-- Either the final answer, or the next event. The encoded game is carried along. -/
abbrev St := (Bool × Inst) ⊕ (Event × Inst)

abbrev stCode : St → List Bool := sumCode (prodCode boolCode iCode) (prodCode evCode iCode)

/-- Run `dispatch` once and answer its query, if any. -/
def work (x : Event × Inst) : St :=
  match dispatchT solver x.1 with
  | .inl b => .inl (b, x.2)
  | .inr y => .inr (.inr (replyRaw (x.2, y.1), y.2), x.2)

/-- One step of the solver. A finished state does not move. -/
def step : St → St
  | .inl x => .inl x
  | .inr x => work solver x

def distr : TAct × Inst → (Bool × Inst) ⊕ ((QData × Tape) × Inst)
  | (.inl b, c) => .inl (b, c)
  | (.inr y, c) => .inr (y, c)

noncomputable def distrP : Procedure (prodCode tCode iCode)
    (sumCode (prodCode boolCode iCode) (prodCode (prodCode qCode ecPad) iCode)) distr :=
  (tail.comp ((identity (prodCode tCode iCode)).result (ec := id) (h := prodCode tCode iCode)
    (fun _ => rfl))).result (by
      rintro ⟨t | y, c⟩ <;> simp [distr, prodCode, pairBits, sumCode])

noncomputable def branchQ : Procedure (prodCode (prodCode qCode ecPad) iCode) stCode
    (fun y => (.inr (.inr (replyRaw (y.2, y.1.1), y.1.2), y.2) : St)) := by
  let yc := prodCode (prodCode qCode ecPad) iCode
  let c : Procedure yc iCode (fun y => y.2) := second (prodCode qCode ecPad) iCode
  let q : Procedure yc qCode (fun y => y.1.1) :=
    ((first qCode ecPad).comp (first (prodCode qCode ecPad) iCode)).congrFun (fun _ => rfl)
  let tp : Procedure yc ecPad (fun y => y.1.2) :=
    ((second qCode ecPad).comp (first (prodCode qCode ecPad) iCode)).congrFun (fun _ => rfl)
  let r : Procedure yc boolCode (fun y => replyRaw (y.2, y.1.1)) :=
    (replyProc.comp (c.pair q)).congrFun (fun _ => rfl)
  let tapeRaw : Procedure yc id (fun y => ecPad y.1.2) := tp.result (fun _ => rfl)
  let ev : Procedure yc evCode (fun y => (.inr (replyRaw (y.2, y.1.1), y.1.2) : Event)) :=
    ((prepend (id : List Bool → List Bool) [true]).comp
      (Procedure.cons.comp (r.pair tapeRaw))).result (fun _ => rfl)
  exact ((sumRight (prodCode boolCode iCode) (prodCode evCode iCode)).comp (ev.pair c)).congrFun
    (fun _ => rfl)

noncomputable def workP (dp : Dialogue.ProcedureOf eiPad ecPad (Control.dispatch solver)) :
    Procedure (prodCode evCode iCode) stCode (work solver) :=
  ((casesSum (sumLeft (prodCode boolCode iCode) (prodCode evCode iCode)) branchQ).comp
    (distrP.comp ((dispatchTP solver dp).left iCode))).congrFun (by
      rintro ⟨e, c⟩
      simp only [Function.comp_apply, work]
      cases dispatchT solver e with
      | inl b => rfl
      | inr y => rfl)

noncomputable def stepP (dp : Dialogue.ProcedureOf eiPad ecPad (Control.dispatch solver)) :
    Procedure stCode stCode (step solver) :=
  (casesSum (sumLeft (prodCode boolCode iCode) (prodCode evCode iCode)) (workP solver dp)).congrFun (by
    rintro (x | x) <;> rfl)

theorem iterate_step_inl (n : ℕ) (y : Bool × Inst) : ((step solver)^[n]) (.inl y) = .inl y :=
  Function.iterate_fixed rfl n

/-- The answer held by a finished state. -/
def extract : St → Bool := Sum.elim Prod.fst (fun _ => false)

noncomputable def extractP : Procedure stCode boolCode extract :=
  casesSum (first boolCode iCode) (constant (prodCode evCode iCode) boolCode false)

/-! ## A session of the price machine is a run of `step` -/

variable {solver} in
/-- If the oracle of a session answers every query like `replyRaw`, then iterating `step`
follows the session: after `n` steps the state holds the final answer, and before that
each state holds an event whose code is within the width bound of the session. -/
theorem session_iterate (c : Inst) (pub : PublicInput) (reply : Transcript → Word → Bool)
    (hreply : ∀ (h : Transcript) (t : Tape), t.input = pub → ∀ q : Query t.input.goods,
      reply h (priceQuery q.index q.prices) = replyRaw (c, (q.index.val, List.ofFn q.prices)))
    {L : ℕ} {s : Event} {h : Transcript} {b : Bool} {out : Transcript} {n : ℕ}
    (hs : Dialogue.Session eiPad ecPad (Control.dispatch solver) reply L s h b out n)
    (hin : (startTape s).input = pub) :
    ((step solver)^[n]) (.inr (s, c)) = .inl (b, c) ∧
      ∀ i, i < n → ∃ s', ((step solver)^[i]) (.inr (s, c)) = .inr (s', c) ∧ (evCode s').length ≤ L := by
  induction hs with
  | @done s h b hr hlen =>
    refine ⟨?_, ?_⟩
    · change step solver (.inr (s, c)) = _
      simp only [step, work, dispatchT_of_inl hr]
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨s, rfl, hlen⟩
  | @query s h word carry b out n hr hlen hw rest ih =>
    obtain ⟨hcarry, q, hq, rfl⟩ := dispatchT_of_inr hr
    have hstep : step solver (.inr (s, c)) =
        .inr (.inr (reply h (priceQuery q.index q.prices), carry), c) := by
      simp only [step, work, hq]
      rw [hreply h carry (hcarry ▸ hin) q]
    have hin' : (startTape (.inr (reply h (priceQuery q.index q.prices), carry))).input = pub := by
      rw [resume_tape_input, hcarry]; exact hin
    obtain ⟨ih1, ih2⟩ := ih hin'
    refine ⟨by rw [Function.iterate_succ_apply, hstep]; exact ih1, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨s, rfl, hlen⟩
    | succ k =>
      obtain ⟨s', e, hl⟩ := ih2 k (by omega)
      exact ⟨s', by rw [Function.iterate_succ_apply, hstep]; exact e, hl⟩

end ParityGames
