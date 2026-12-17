import TimeTravelZF.BoundaryTransport
import TimeTravelZF.CounterPrefixReflection
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Aux.Replay.Numeric.Internal.Script.Counter.Evaluation

variable {rel : Program 3}

/-- Both results require a local simulation in object arithmetic. -/
noncomputable def consistencyOfLocal (L : systems.Local rel) :
    WithStop (game 0) conZF :=
  transport L ZFReduction.consistency

noncomputable def piOneOfLocal (L : systems.Local rel)
    {k : Nat} {δ : Signed.Formula} (r : Nat) (h : Graph.Bounded.Matrix δ)
    (ok : (ZFReduction.Prefix.all r δ).arity ≤ k) :
    WithStop (game 0) (Reflection.instanceAt k (ZFReduction.Prefix.all r δ)) :=
  transport L (ZFReduction.reflectPiOne r h ok)

end TimeTravelZF.Inaccessible.Deduction
