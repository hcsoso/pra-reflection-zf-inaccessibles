import TimeTravelZF.ReplaceIdentify

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

def replacementBase (extra : Program 3) : Separate.Replacement (more (books extra)) := by
  intro m Γ k a sc
  let b := books extra
  have e : Proof Γ (.eq (.app (.proj 0) (inputs a k)) a) := .equation (.proj 0 _)
  have funStep := functionalStep extra sc Source.Family.coincide (coincide extra k sc)
  let finish := Source.Family.functionalStep Source.Family.coincide
  have hitOk := hitStep b sc e finish funStep
  have lookupOk := lookupStep b sc e (Source.Family.hitStep finish) hitOk
  have inputOk := inputStep b sc e (Source.Family.lookup (Source.Family.hitStep finish)) lookupOk
  have comparison := compareStep b sc e Source.allOutputs inputOk
  exact start b k a sc (Source.Family.compareStep Source.allOutputs) comparison

/-- Close the extension slot with the always-false test. -/
def scanner := full (.zero 3)

def everyRow : rows scanner :=
  Separate.allRows _ (replacementBase (.zero 3))

def refutation (z : Term n) (ok : Proof Δ (.eq (.unary refuteZF z) .one)) :
    Proof Δ (provesAt scanner (.unary (Source.compileWith Source.sourceBuilder) z) .zero) :=
  normalizedRefutation everyRow z ok

def conclusion (z b : Term n) (ok : Proof Δ (.eq (.binary checkZF z b) .one)) :
    Proof Δ (provesAt scanner (conclusionAddress z b) (deniedCtx (rendered b) .zero)) :=
  normalizedConclusion everyRow z b ok

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
