import OAI.Optimization.LinearProgramming.OracleSpec.ArithmeticEncoding
import OAI.Computability.QuantumFactoring.BitStackRationalDivision
import OAI.Computability.QuantumFactoring.BitStackMultiplier
import OAI.Computability.QuantumFactoring.BitStackIteration

/-!
# Reading rationals from a query word

The price machine writes its queries in a wire format: an index, then the prices, each
as a sign bit followed by two framed binary numbers. The procedure library of
`openai/math` computes with a different code for rationals (`ratCode`).
This file gives polynomial-time procedures that read the wire format:
`wireGet` returns the `k`-th price of a wire list.

It also restates the natural power procedure `binaryPow`. The upstream file
`BitStackPowers.lean` has the same 20 lines but imports 100 unrelated files.
-/

namespace ParityGames

open OAI OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming.OracleSpec

/-! ## Natural powers (restated from `BitStackPowers.lean` of `openai/math`, Apache 2.0) -/

theorem bits_length_pow (a k : ℕ) : (a ^ k).bits.length ≤ k * a.bits.length + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := bits_length_mul (a ^ k) a
    rw [pow_succ]; nlinarith

def powerStep (s : ℕ × ℕ) : ℕ × ℕ := (s.1, s.2 * s.1)

theorem powerStep_iterate (s : ℕ × ℕ) (i : ℕ) : (powerStep^[i]) s = (s.1, s.2 * s.1 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [powerStep, pow_succ, Nat.mul_assoc]

/-- `(k, b) ↦ b ^ k`, with the exponent in unary and the base in binary. -/
noncomputable def binaryPow : Procedure (prodCode unaryCode Nat.bits) Nat.bits (fun x => x.2 ^ x.1) := by
  let a := first Nat.bits Nat.bits
  let b := second Nat.bits Nat.bits
  let step : Procedure (prodCode Nat.bits Nat.bits) (prodCode Nat.bits Nat.bits) powerStep :=
    a.pair (binaryMul.comp (b.pair a))
  let rep := step.iterate (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1) (by
    intro n s i hi
    rw [powerStep_iterate]
    have hm := bits_length_mul s.2 (s.1 ^ i)
    have hp := bits_length_pow s.1 i
    simp only [prodCode, pairBits_length, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    nlinarith)
  let e := first unaryCode Nat.bits
  let x := second unaryCode Nat.bits
  exact ((second Nat.bits Nat.bits).comp (rep.comp (e.pair (x.pair (constant _ Nat.bits 1))))).congrFun (by
    intro x; change ((powerStep^[x.1]) (x.2, 1)).2 = x.2 ^ x.1
    rw [powerStep_iterate]; simp)

/-! ## Wire lists of rationals -/

/-- A list of rationals in the wire format of the price machine. -/
def ratsWire (l : List ℚ) : Word := l.flatMap encodeRat

/-- A nonempty wire list, given as head and tail. -/
def consWire (x : ℚ × List ℚ) : Word := encodeRat x.1 ++ ratsWire x.2

theorem ratsWire_cons (x : ℚ) (xs : List ℚ) : ratsWire (x :: xs) = consWire (x, xs) := by
  simp [ratsWire, consWire]

theorem ratsWire_length_drop (l : List ℚ) (i : ℕ) :
    (ratsWire (l.drop i)).length ≤ (ratsWire l).length := by
  have h : ratsWire l = ratsWire (l.take i) ++ ratsWire (l.drop i) := by
    unfold ratsWire
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h, List.length_append]
  omega

theorem iterate_tail {α : Type} (l : List α) (i : ℕ) : (List.tail^[i]) l = l.drop i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih]; simp

/-- Forget the type: the bits of a wire list as a plain word. -/
noncomputable def rawWire : Procedure ratsWire id ratsWire :=
  (identity ratsWire).result (ec := id) (h := ratsWire) (fun _ => rfl)

/-- Split a wire list into head and tail. The empty list gives head `0`. -/
noncomputable def wireUncons : Procedure ratsWire consWire (fun l => (l.headD 0, l.tail)) :=
  (conditional (isEmpty.comp rawWire) (constant ratsWire id (ratsWire [0])) rawWire).result
    (ec := consWire) (h := fun l => (l.headD 0, l.tail)) (by
      intro l
      cases l with
      | nil => simp [ratsWire, consWire]
      | cons x xs =>
        have h : (ratsWire (x :: xs)).isEmpty = false := by
          simp [ratsWire, encodeRat]
        simp only [Function.comp_apply, h, Bool.false_eq_true, ite_false, List.headD_cons,
          List.tail_cons]
        exact ratsWire_cons x xs)

noncomputable def rawCons : Procedure consWire id consWire :=
  (identity consWire).result (ec := id) (h := consWire) (fun _ => rfl)

noncomputable def consSign : Procedure consWire boolCode (fun x => decide (x.1.num < 0)) :=
  (head.comp rawCons).congrFun (by intro x; simp [consWire, encodeRat])

noncomputable def consRest : Procedure consWire (prodCode Nat.bits (prodCode Nat.bits ratsWire))
    (fun x => (x.1.num.natAbs, (x.1.den, x.2))) :=
  (tail.comp rawCons).result (by
    intro x
    simp [consWire, encodeRat, encodeNat, prodCode, pairBits, quoteBits_eq_frame, List.append_assoc])

noncomputable def consHead : Procedure consWire ratCode (fun x => x.1) := by
  let absP := (first Nat.bits (prodCode Nat.bits ratsWire)).comp consRest
  let denP := (first Nat.bits ratsWire).comp ((second Nat.bits (prodCode Nat.bits ratsWire)).comp consRest)
  exact (makeRat.comp ((signedInt.comp (consSign.pair absP)).pair denP)).congrFun (by
    intro x
    change mkRat (intOfSign (intData x.1.num)) x.1.den = x.1
    rw [intOfSign_data]
    exact Rat.mkRat_self x.1)

noncomputable def consTail : Procedure consWire ratsWire (fun x => x.2) :=
  ((second Nat.bits ratsWire).comp
    ((second Nat.bits (prodCode Nat.bits ratsWire)).comp consRest)).congrFun (fun _ => rfl)

/-- First rational of a wire list, `0` if the list is empty. -/
noncomputable def wireHead : Procedure ratsWire ratCode (fun l => l.headD 0) :=
  (consHead.comp wireUncons).congrFun (fun _ => rfl)

noncomputable def wireTail : Procedure ratsWire ratsWire List.tail :=
  (consTail.comp wireUncons).congrFun (fun _ => rfl)

noncomputable def wireDrop : Procedure (prodCode unaryCode ratsWire) ratsWire (fun x => x.2.drop x.1) :=
  (wireTail.iterate Polynomial.X (by
    intro n a i _
    rw [iterate_tail, Polynomial.eval_X]
    have := ratsWire_length_drop a i
    omega)).congrFun (by intro x; exact iterate_tail x.2 x.1)

/-- The `k`-th rational of a wire list (`k` in unary), `0` if out of range. -/
noncomputable def wireGet : Procedure (prodCode unaryCode ratsWire) ratCode
    (fun x => (x.2.drop x.1).headD 0) :=
  (wireHead.comp wireDrop).congrFun (fun _ => rfl)

end ParityGames
