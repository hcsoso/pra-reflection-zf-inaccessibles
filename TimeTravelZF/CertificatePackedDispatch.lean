import TimeTravelZF.CertificatePackedBranch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


namespace Profile
variable (P : Profile)
open AnswerCode.Route.Enumeration (descend)
open SourceProgram (value)
open SourceProgram.Checked.AllowanceRead (target)
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.RankRead (grade)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open ClaimCode.Matching (numbers linksAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open PathFold.Packed.Vector (bank tail)

open ClaimCode.Path.ArithmeticRead.Logic.Machine (body)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (insideCtx up localTuple)
open AnswerCode.Route.Enumeration (extent)
open Maximal (existsCode)
open PathFold.Packed.Vector (layout pack subPack)
open Template.Bundle (fourArgs fourTail fourGoal fourWidth)
open Recover (fresh)
variable {Δ : List (Formula n)}

open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl lhsAt rhsAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (onTag thirdCase fourthCase)
open PathFold.Packed.Vector (Equal)
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs.Test (termEq)
variable {x i a b j₀ : Term n} {v : Fin 23 → Term n}

def decode (i : Term n) (same : Equal Δ (Vector.read x 23) v)
    (form : Proof Δ (.eq (v 1) (cons j₀ a))) {l r : Term n}
    (leftEq : Proof Δ (.eq (fst a) l)) (rightEq : Proof Δ (.eq (snd a) r)) :
    Proof Δ (.eq (.binary P.branch i x) (P.choose v i j₀ l r a)) := by
  have src := (mapOne .pred ((same 1).eqTrans (form.eqTrans (nodeEq j₀ a)))).eqTrans (predSucc _)
  have tag := (mapOne .leftCode src).eqTrans (pairFields.left j₀ a)
  have rest := (mapOne .rightCode src).eqTrans (pairFields.right j₀ a)
  have e : Equal Δ (raw i x) (ports v i j₀ l r a) := by
    intro k
    refine Fin.cases (.refl _) (fun k => ?_) k
    refine Fin.cases tag (fun k => ?_) k
    refine Fin.cases ((mapOne .leftCode rest).eqTrans leftEq) (fun k => ?_) k
    refine Fin.cases ((mapOne .rightCode rest).eqTrans rightEq) (fun k => ?_) k
    exact Fin.cases rest same k
  have h := (P.branchEq i x).eqTrans (e.term P.schema)
  rw [specialize] at h
  exact h

def pairDispatch (i : Term n) (same : Equal Δ (Vector.read x 23) v)
    (form : Proof Δ (.eq (v 1) (Translation.split (.numeral 2) a b))) :
    Proof Δ (.eq (.binary P.branch i x) (.ternary .ifZero i (P.left v a) (P.right v a b))) :=
  (P.decode i same form (pairFields.left a b) (pairFields.right a b)).eqTrans (thirdCase _ _ _ _)

def leftDispatch (same : Equal Δ (Vector.read x 23) v)
    (form : Proof Δ (.eq (v 1) (Translation.split (.numeral 2) a b))) :
    Proof Δ (.eq (.binary P.branch .zero x) (P.left v a)) :=
  (P.pairDispatch .zero same form).eqTrans (zeroBranch _ _)

def rightDispatch (same : Equal Δ (Vector.read x 23) v)
    (form : Proof Δ (.eq (v 1) (Translation.split (.numeral 2) a b))) :
    Proof Δ (.eq (.binary P.branch .one x) (P.right v a b)) :=
  (P.pairDispatch .one same form).eqTrans (succBranch _ _ _)

def binderDispatch (same : Equal Δ (Vector.read x 23) v)
    (form : Proof Δ (.eq (v 1) (cons (.numeral 3) a))) :
    Proof Δ (.eq (.binary P.branch .zero x) (P.binder v a)) :=
  (P.decode .zero same form (.refl _) (.refl _)).eqTrans (fourthCase _ _ _ _)

end Profile
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename