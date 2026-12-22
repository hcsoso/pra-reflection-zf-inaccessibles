import TimeTravelZF.CertificateSessionHistoryStartPhysical

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Arithmetic.Certificate
open ScannerCode (fixedP)
open Pattern (eval numeralEval)
open Slot (Ports)
open Slot.compiled (one three fixed)
open History.Generate
variable {n : Nat} {slot : Slot 2} {Δ : List (Formula n)}
set_option maxHeartbeats 360000

namespace Session
namespace PhysicalLaunch


def first : Program 1 := leftCode.apply₁ (.proj 0)
def second : Program 1 := leftCode.apply₁ (rightCode.apply₁ (.proj 0))
def third : Program 1 := rightCode.apply₁ (rightCode.apply₁ (.proj 0))
def arguments : Program 3 := pairCode.apply₂ (.proj 0) (pairCode.apply₂ (.proj 1) (.proj 2))

def pack (r : Program 3) := r.apply₃ first second third
def unpack (q : Program 1) := q.apply₁ arguments

def roundTrip (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (r : Program 3) (x y z : Term n) :
    Procedure slot Δ (.eq (.ternary (unpack (pack r)) x y z) (.ternary r x y z)) := by
  let σ := triple x y z
  let a := Travel.pair x (Travel.pair y z)
  let τ : Fin 1 → Term n := Fin.cases a Fin.elim0
  have t : ArithmeticRow Δ (.eq (.app arguments σ) a) :=
    .binaryApp .pairCode (.project σ 0) (.binaryApp .pairCode (.project σ 1) (.project σ 2))
  have h : Procedure slot Δ (.eq a a) := .small gt (.refl _)
  have v := Procedure.second lt h
  have f : ArithmeticRow Δ (.eq (.app first τ) (fst a)) :=
    .unaryApp .leftCode (.project τ 0)
  have g : ArithmeticRow Δ (.eq (.app second τ) (fst (snd a))) :=
    .unaryApp .leftCode (.unaryApp .rightCode (.project τ 0))
  have l : ArithmeticRow Δ (.eq (.app third τ) (snd (snd a))) :=
    .unaryApp .rightCode (.unaryApp .rightCode (.project τ 0))
  exact .chainEq gt (.small gt (.unaryApp (pack r) t))
    (.applyThree gt r (.chainEq gt (.small gt f) (Procedure.first lt h))
      (.chainEq gt (.small gt g) (Procedure.first lt v))
      (.chainEq gt (.small gt l) (Procedure.second lt v)))

/-- The three ternary ports already serve the scanner and both searches.
    User unary ports 4 and 5 become ports 7 and 8 after binding. -/
def packCode (x : Term n) :=
  GateCode.threeArgs x (fixedP first) (fixedP second) (fixedP third)

def ports (P : Ports) (ticket reply : Term 2) : Ports :=
  { P with unary := fun
    | 4 => packCode ticket
    | 5 => packCode reply
    | i => P.unary i }

def ticketMark (d : Nat) (wide : 7 < d) :=
  Slot.unaryMark (.proj (⟨6,Nat.lt_trans (by decide) wide⟩ : Fin d))

def replyMark (d : Nat) (wide : 7 < d) :=
  Slot.unaryMark (.proj (⟨7,wide⟩ : Fin d))

def dispatch (d : Nat) (wide : 7 < d) := unpack (ticketMark d wide)
def continuation (d : Nat) (wide : 7 < d) := unpack (replyMark d wide)

def unpackCode (x : Term n) := PathCode.unary (RootCode.gate (packCode x)) (fixedP arguments)

variable {ρ : Fin n → Nat} {x : Term n} {r : Program 3}

theorem packEval (h : Pattern.eval ρ x = program r) :
    Pattern.eval ρ (packCode x) = program (pack r) :=
  GateCode.threeArgsEq h (numeralEval _ _) (numeralEval _ _) (numeralEval _ _)

theorem unpackEval (h : Pattern.eval ρ x = program r) :
    Pattern.eval ρ (unpackCode x) = program (unpack (pack r)) :=
  PathCode.unaryEq (RootCode.gateEval ρ (packEval h)) (numeralEval _ _)

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
