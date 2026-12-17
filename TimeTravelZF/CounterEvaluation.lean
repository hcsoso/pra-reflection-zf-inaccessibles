import TimeTravelZF.CounterImport

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Template

variable {n k : Nat} {δ : Signed.Formula} {Δ : List (Formula n)}

def numeralCover : (m : Nat) → Clauses.Covers Δ (.numeral m) m Term.numeral
  | 0 => fun i h => False.elim (Nat.not_lt_zero i h)
  | m+1 => by
    have more := (numeralCover m).more
    rw [Rename.extendNumerals] at more
    exact more

def valuePatterns (js : List Nat) := js.map (fun j => Pattern.value j j)
def environment (k : Nat) : Rename.Slots (k+2) := fun j => (inputs k).getD j .zero

def supplyValues (δ : Signed.Formula) (js : List Nat) (ok : ∀ i ∈ js, i < k+1) :
    Supply (assumptions k δ) (environment k) Term.numeral (actual k δ) (valuePatterns js) := by
  match js with
  | [] => exact .nil
  | i :: js =>
    have lt : i < (inputs k).length := by rw [inputCount]; exact ok i (by simp)
    have e : (inputs k)[i]? = some (environment k i) := by
      simp only [environment,List.getD,List.getElem?_eq_getElem lt,Option.getD_some]
    exact .cons (boundValues k δ i _ e) (supplyValues δ js (fun j h => ok _ (List.mem_cons_of_mem _ h)))
termination_by structural js

def evaluationContext (k : Nat) (δ : Signed.Formula) :=
  Pattern.ofZF (ZF.Omega.translate (k+1) δ) :: valuePatterns (List.range (k+1))

def Instance.supply (h : Instance k δ) :
    Supply (assumptions k δ) (environment k) Term.numeral (actual k δ) (evaluationContext k δ) := by
  refine .cons ?_ (supplyValues δ _ (fun i hi => List.mem_range.mp hi))
  rw [Pattern.quoted]
  exact h.matrixHere

def instanceCover (k : Nat) (δ : Signed.Formula) :
    Clauses.Covers (assumptions k δ) (.unary .succ (matrixFocus k δ).depth) (k+2) Term.numeral := by
  rw [matrixDepth]
  exact numeralCover (k+2)

def Evaluation (k : Nat) (δ : Signed.Formula) :=
  Recipe (environment k) Term.numeral (k+2) (evaluationContext k δ)

def evaluationRun (ev : Evaluation k δ) : AtInstance k δ ev.program ev.cost :=
  fun h => ev.run _ (instanceCover k δ) h.scope h.supply

noncomputable def reflectEvaluation (ok : (universal δ).arity ≤ k)
    (ev : Evaluation k δ) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectInstance ok (evaluationRun ev)

end TimeTravelZF.ZFReduction
