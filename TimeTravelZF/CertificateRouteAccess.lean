import TimeTravelZF.CertificateRouteSupply

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)

open Compiler.Layout (localInputs)
open Uniform (hypotheses)
namespace Site
variable {B : Compiler.Layout} (S : Site B)


def previous (a : Term 2) := double (a.subst ρ)

def contextSuffix :
    Proof localInputs (suffixAt (.numeral 3) (S.inside.tail 0) (S.space.tail 2)) := by
  have h := andOk S.keyOk (atAddressOk B.trial S.argument (ClaimCode.safe _ body))
  let G := S.space.push h
  let E := evidence B.trial (T B) body
  have first := suffixNext (suffixZero (Δ := localInputs)
    (cons E (outerCtx (cons (existsCode E) (outerCtx (G.tail 0))))))
  have second := suffixNext (first.eqTrans (Template.extendShift _ _))
  have shift := (mapOne Shift.liftContext (G.shift 0)).eqTrans (G.shift 1)
  exact suffixNext (second.eqTrans shift)

namespace Supply
variable {a : Supply B} {xs : List (Supply B)}
def lift (a : Supply B) := previous a.formula

def valid (a : Supply B) : Proof localInputs (well (layer B) (lift a)) := by
  have h := liftProof a.wellFormed
  simp only [well,Formula.subst,Term.subst_binary,Term.subst_one,Plan.subWidth] at h
  exact Lifting.weaken (Lifting.weaken h)

theorem expanded (xs : List (Supply B)) :
    (add S xs).space.tail 2 = prepend (xs.map lift) (S.space.tail 2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (cons (double a.formula) ((extend S xs).tail 2)).subst ρ =
      cons (lift a) (prepend (xs.map lift) (S.space.tail 2))
    rw [← ih]
    simp only [double,raisedGoal,Pattern.substCons,Term.subst_binary,Term.subst_zero]
    rfl

def access (ys zs : List (Supply B)) (a : Supply B) :
    (add S (ys ++ a :: zs)).fact (lift a) := by
  let V := add S (ys ++ a :: zs)
  have e := V.contextSuffix
  rw [expanded,List.map_append,List.map_cons] at e
  have p : prepend (ys.map lift ++ lift a :: zs.map lift) (S.space.tail 2) =
      prepend (ys.map lift) (cons (lift a) (prepend (zs.map lift) (S.space.tail 2))) := by
    simp only [prepend,List.foldr_append,List.foldr_cons]
  rw [p] at e
  exact ⟨_,indexed (V.inside.valid 0) (valid a) (suffixPrefix (ys.map lift) e)⟩

end Supply

end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode