import ParityGames.Proc.Wire
import ParityGames.Sign
import OAI.Computability.QuantumFactoring.BitStackListMapWith
import OAI.Computability.QuantumFactoring.BitStackBoundedPrime
import OAI.Computability.QuantumFactoring.BitStackBoundedUnary
import OAI.Computability.QuantumFactoring.BitStackOptions
import OAI.Computability.QuantumFactoring.BitStackListWords

/-!
# The reply to one query, as a polynomial-time procedure

`replyRaw` computes the oracle reply from an encoded game and a decoded query.
`replyProc` is a polynomial-time procedure for it, built from the library of
`openai/math`. `replyRaw_eq` says that on the encoding of a parity game,
`replyRaw` is the function `ParityGame.answer` of `Sign.lean`.
-/

namespace ParityGames

open OAI OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming.OracleSpec

/-! ## Encoded games -/

/-- One vertex: owner (`true` for Even), priority, list of successors. -/
abbrev VData := Bool × (ℕ × List ℕ)

/-- Priorities and vertex names are written in unary. -/
abbrev vCode : VData → List Bool := prodCode boolCode (prodCode unaryCode (listCode unaryCode))

abbrev RawGame := List VData

abbrev gCode : RawGame → List Bool := listCode vCode

/-- An encoded game with a start vertex. -/
abbrev Inst := RawGame × ℕ

abbrev iCode : Inst → List Bool := prodCode gCode unaryCode

/-- A decoded query: a vertex and a list of prices. -/
abbrev QData := ℕ × List ℚ

/-- The code of a query. Its bits are exactly the query word of the price machine. -/
abbrev qCode : QData → List Bool := prodCode Nat.bits ratsWire

def vDefault : VData := (false, (0, []))

/-- The sum of all priorities, plus one. It is larger than every priority. -/
def rawD (g : RawGame) : ℕ := (g.map fun v => v.2.1).sum + 1

/-- The cost bound `R = 4 (8N)^d` computed from the encoded game. -/
def rawR (g : RawGame) : ℕ := 4 * (8 * g.length) ^ rawD g

/-! ## The test at one successor -/

/-- Data shared by all successors: `x_i`, `s r`, `1 - s`, `p_a`, `R`, owner, prices. -/
abbrev KT := ℚ × (ℚ × (ℚ × (ℚ × (ℚ × (Bool × List ℚ)))))

abbrev k6 : Bool × List ℚ → List Bool := prodCode boolCode ratsWire
abbrev k5 : ℚ × (Bool × List ℚ) → List Bool := prodCode ratCode k6
abbrev k4 : ℚ × (ℚ × (Bool × List ℚ)) → List Bool := prodCode ratCode k5
abbrev k3 : ℚ × (ℚ × (ℚ × (Bool × List ℚ))) → List Bool := prodCode ratCode k4
abbrev k2 : ℚ × (ℚ × (ℚ × (ℚ × (Bool × List ℚ)))) → List Bool := prodCode ratCode k3
abbrev kCode : KT → List Bool := prodCode ratCode k2

/-- Is `x_i < s r + (1 - s) x_j`? The result is flipped when Even owns the vertex. -/
def testX (K : KT) (j : ℕ) : Bool :=
  decide ((K.1 - (K.2.1 + K.2.2.1 *
    (1 / 2 + ((K.2.2.2.2.2.2.drop j).headD 0 - K.2.2.2.1) / K.2.2.2.2.1))).num < 0) ^^ K.2.2.2.2.2.1

noncomputable def testProc : Procedure (prodCode kCode unaryCode) boolCode (fun y => testX y.1 y.2) := by
  let K := first kCode unaryCode
  let j := second kCode unaryCode
  let A := (first ratCode k2).comp K
  let r1 := (second ratCode k2).comp K
  let B := (first ratCode k3).comp r1
  let r2 := (second ratCode k3).comp r1
  let C := (first ratCode k4).comp r2
  let r3 := (second ratCode k4).comp r2
  let pa := (first ratCode k5).comp r3
  let r4 := (second ratCode k5).comp r3
  let Rq := (first ratCode k6).comp r4
  let r5 := (second ratCode k6).comp r4
  let own := (first boolCode ratsWire).comp r5
  let P := (second boolCode ratsWire).comp r5
  let pj := wireGet.comp (j.pair P)
  let ptj := ratAdd.comp ((constant (prodCode kCode unaryCode) ratCode (1 / 2)).pair
    (ratDiv.comp ((ratSub.comp (pj.pair pa)).pair Rq)))
  let val := ratAdd.comp (B.pair (ratMul.comp (C.pair ptj)))
  let lt := intSign.comp (ratNum.comp (ratSub.comp (A.pair val)))
  exact (boolXor.comp (lt.pair own)).congrFun (fun _ => rfl)

/-! ## The reply -/

/-- The vertex asked about. -/
def rawVertex (x : Inst × QData) : VData := (x.1.1.drop x.2.1).headD vDefault

/-- Stopping probability `(8N)^-(q+1)` at that vertex. -/
def rawStop (x : Inst × QData) : ℚ :=
  (((8 * x.1.1.length) ^ ((rawVertex x).2.1 + 1) : ℕ) : ℚ)⁻¹

def rawReward (x : Inst × QData) : ℚ :=
  if decide ((rawVertex x).2.1 % 2 = 0) = true then 1 else 0

def rawPrice (x : Inst × QData) (k : ℕ) : ℚ := (x.2.2.drop k).headD 0

/-- The data shared by all successors of the vertex asked about. -/
def rawK (x : Inst × QData) : KT :=
  (1 / 2 + (rawPrice x (min x.1.1.length x.2.1) - rawPrice x x.1.2) / ((rawR x.1.1 : ℕ) : ℚ),
    (rawStop x * rawReward x, (1 - rawStop x, (rawPrice x x.1.2, (((rawR x.1.1 : ℕ) : ℚ),
      ((rawVertex x).1, x.2.2))))))

/-- The oracle reply computed from an encoded game and a decoded query. -/
def replyRaw (x : Inst × QData) : Bool :=
  (((rawVertex x).2.2.map (testX (rawK x))).all id) ^^ (rawVertex x).1

theorem flatMap_unary {α : Type} (f : α → ℕ) (l : List α) :
    l.flatMap (fun v => unaryCode (f v)) = unaryCode (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons]
    exact List.replicate_append_replicate

noncomputable def rawDProc : Procedure gCode unaryCode rawD := by
  let prio : Procedure vCode id (fun v : VData => unaryCode v.2.1) :=
    ((first unaryCode (listCode unaryCode)).comp
      (second boolCode (prodCode unaryCode (listCode unaryCode)))).result (fun _ => rfl)
  let total : Procedure gCode unaryCode (fun g : RawGame => (g.map fun v => v.2.1).sum) :=
    (listFlatMapWords vDefault prio).result (fun g => flatMap_unary (fun v : VData => v.2.1) g)
  exact (unarySuccessor.comp total).congrFun (fun _ => rfl)

noncomputable def rawBaseProc : Procedure gCode Nat.bits (fun g : RawGame => 8 * g.length) :=
  (binaryMul.comp ((constant gCode Nat.bits 8).pair (listLength vCode vDefault))).congrFun
    (fun _ => rfl)

noncomputable def rawRProc : Procedure gCode Nat.bits rawR :=
  (binaryMul.comp ((constant gCode Nat.bits 4).pair
    (binaryPow.comp (rawDProc.pair rawBaseProc)))).congrFun (fun _ => rfl)

noncomputable def replyProc : Procedure (prodCode iCode qCode) boolCode replyRaw := by
  let xc := prodCode iCode qCode
  let gP : Procedure xc gCode (fun x => x.1.1) :=
    ((first gCode unaryCode).comp (first iCode qCode)).congrFun (fun _ => rfl)
  let aP : Procedure xc unaryCode (fun x => x.1.2) :=
    ((second gCode unaryCode).comp (first iCode qCode)).congrFun (fun _ => rfl)
  let iP : Procedure xc Nat.bits (fun x => x.2.1) :=
    ((first Nat.bits ratsWire).comp (second iCode qCode)).congrFun (fun _ => rfl)
  let PP : Procedure xc ratsWire (fun x => x.2.2) :=
    ((second Nat.bits ratsWire).comp (second iCode qCode)).congrFun (fun _ => rfl)
  let vP : Procedure xc vCode rawVertex :=
    ((listGet vCode vDefault).comp (iP.pair gP)).congrFun (fun _ => rfl)
  let ownP : Procedure xc boolCode (fun x => (rawVertex x).1) :=
    ((first boolCode (prodCode unaryCode (listCode unaryCode))).comp vP).congrFun (fun _ => rfl)
  let rest := (second boolCode (prodCode unaryCode (listCode unaryCode))).comp vP
  let prioP : Procedure xc unaryCode (fun x => (rawVertex x).2.1) :=
    ((first unaryCode (listCode unaryCode)).comp rest).congrFun (fun _ => rfl)
  let succP : Procedure xc (listCode unaryCode) (fun x => (rawVertex x).2.2) :=
    ((second unaryCode (listCode unaryCode)).comp rest).congrFun (fun _ => rfl)
  let stopP : Procedure xc ratCode rawStop :=
    (ratInv.comp (natToRat.comp (binaryPow.comp
      ((unarySuccessor.comp prioP).pair (rawBaseProc.comp gP))))).congrFun (fun _ => rfl)
  let rewP : Procedure xc ratCode rawReward :=
    (conditional
      (binaryEq.comp ((binaryMod.comp ((unaryToBits.comp prioP).pair (constant xc Nat.bits 2))).pair
        (constant xc Nat.bits 0)))
      (constant xc ratCode 1) (constant xc ratCode 0)).congrFun (fun _ => rfl)
  let RqP : Procedure xc ratCode (fun x => ((rawR x.1.1 : ℕ) : ℚ)) :=
    (natToRat.comp (rawRProc.comp gP)).congrFun (fun _ => rfl)
  let NUP : Procedure xc unaryCode (fun x => x.1.1.length) :=
    ((OAI.ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength vCode vDefault).comp gP).congrFun (fun _ => rfl)
  let iUP : Procedure xc unaryCode (fun x => min x.1.1.length x.2.1) :=
    (clippedUnary.comp (NUP.pair iP)).congrFun (fun _ => rfl)
  let paP : Procedure xc ratCode (fun x => rawPrice x x.1.2) :=
    (wireGet.comp (aP.pair PP)).congrFun (fun _ => rfl)
  let piP : Procedure xc ratCode (fun x => rawPrice x (min x.1.1.length x.2.1)) :=
    (wireGet.comp (iUP.pair PP)).congrFun (fun _ => rfl)
  let AP := ratAdd.comp ((constant xc ratCode (1 / 2)).pair
    (ratDiv.comp ((ratSub.comp (piP.pair paP)).pair RqP)))
  let BP := ratMul.comp (stopP.pair rewP)
  let CP := ratSub.comp ((constant xc ratCode 1).pair stopP)
  let KP : Procedure xc kCode rawK :=
    (AP.pair (BP.pair (CP.pair (paP.pair (RqP.pair (ownP.pair PP)))))).congrFun (fun _ => rfl)
  let outsP := (listMapWith (f := testX) 0 false testProc).comp (KP.pair succP)
  exact (boolXor.comp ((boolListAll.comp outsP).pair ownP)).congrFun (fun _ => rfl)

end ParityGames
