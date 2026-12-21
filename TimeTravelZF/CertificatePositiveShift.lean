import TimeTravelZF.CertificatePositiveSave
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 1800000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open Path.ArithmeticRead.Logic.Machine (truthValid truthAnd)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge pairLaw)
open Template (HistoryRow pairMove)
open Translation (split)
open Bounds (inForm)
open Matching (linksAt numbers)
variable {i y : Term n} {L : HistoryInduction.Language}



open Admission.Verify.Issue (covers coversOk underPair underBinder reserveChild)
open AnswerCode.Route.Plan (catalogue)
open AnswerCode.Route.Enumeration (descend extent)
variable {Ξ : List (Formula 2)} {base C page pos src levelWidth : Term 2}

open Path.ArithmeticRead.Logic.Machine (truthNeg truthMove)
open Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth fits)
variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}

open Path.ArithmeticRead.Logic.Machine (body bodyValid)
open Path.ArithmeticRead.Logic.Machine.Eigen (up localTuple insideCtx insideValid fromPremise freshOk localTupleOk)
open Walk (Action)
open Template (extendShift)
open Admission.Verify.Issue (available)
open SourceProgram.Checked.RankRead (grade)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
namespace Positive

def copyValue (a : Term 2) :
    Proof Ξ (.eq (Action.term .shift .zero (value a)) (value a)) := by
  let r : Action 2 := .shift
  have h := Template.Root.fixedZero (Δ := Ξ) r .zero
  have l := (r.link (Δ := Ξ) .zero zeroCode .zero).eqTrans
    (mapTwo .nodeCode h (r.empty .zero))
  exact Template.Root.app r (.numeral 2) (.unary SourceProgram.generator a)
    ((r.link .zero zeroCode (cons zeroCode .zero)).eqTrans (mapTwo .nodeCode h l))

def copyOne (t : Term 1) (h : Proof Ξ (.eq (Action.term .shift .zero x) y)) :
    Proof Ξ (.eq (Action.term .shift .zero (Pattern.expr (fun _ => x) t))
      (Pattern.expr (fun _ => y) t)) :=
  Template.Standard.copyExpr .shift .zero _ _ (fun _ => h) t

def copyCoverage (page a : Term 2) :
    Proof Ξ (.eq (raisedGoal (covers page a)) (covers (up page) a)) := by
  have p : Proof Ξ (.eq (Action.term .shift .zero (available page)) (available (up page))) :=
    copyOne (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame.fuel (.var 0)) (Action.shiftTerm .zero page).symmEq
  have v : Proof Ξ (.eq (Action.term .shift .zero (grade (value a))) (grade (value a))) :=
    copyOne (.unary gradeCode (.var 0)) (copyValue a)
  let σ : Fin 2 → Term 2 := Fin.cases (available page) (Fin.cases (grade (value a)) Fin.elim0)
  let τ : Fin 2 → Term 2 := Fin.cases (available (up page)) (Fin.cases (grade (value a)) Fin.elim0)
  have eq : ∀ i, Proof Ξ (.eq (Action.term .shift .zero (σ i)) (τ i)) :=
    fun i => Fin.cases p (Fin.cases v (fun j => Fin.elim0 j)) i
  let t : Term 2 := .binary .add (.var 1) (.binary .sub (.var 0) (.var 1))
  exact (Action.atom .shift .zero (Pattern.expr σ t) (available page)).eqTrans
    (pairMove 1 (Template.Standard.copyExpr .shift .zero σ τ eq t) p)

def copyMatching (z y i : Term 2) :
    Proof Ξ (.eq (raisedGoal (linksAt (numbers z) y i))
      (linksAt (numbers (up z)) (up y) i)) := by
  have e : Proof Ξ (.eq (up (numbers z)) (numbers (up z))) :=
    (Action.shiftTerm .zero _).eqTrans
      (copyOne (.unary .rightCode (.unary Aux.Replay.Numeric.bindings (.var 0)))
        (Action.shiftTerm .zero z).symmEq)
  exact (Matching.lift _ _ _).eqTrans (mapThree Matching.tableCode (.refl _) e (.refl _))

end Positive

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
