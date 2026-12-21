import TimeTravelZF.CertificatePositiveShift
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

open Path.ArithmeticRead.Logic.Machine (body bodyValid readExists)
open Path.ArithmeticRead.Logic.Machine.Eigen (up localTuple insideCtx insideValid fromPremise freshOk localTupleOk)
open Walk (Action)
open Template (extendShift)
open Maximal (existsCode)
open Admission.Verify.Issue (available)
open SourceProgram.Checked.RankRead (grade)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
namespace Positive

def bindContext (g C page z y i a : Term 2) :=
  insideCtx (cons (Maximal.existsCode (Path.ArithmeticRead.Logic.Machine.body a y))
    (cons C (cons (linksAt (numbers z) y i) (cons (covers page a) g)))) a y

def openBinder (h : Positive Ξ w g page src pos z y i (cons (.numeral 3) a))
    (hc : Proof Ξ (well w C)) :
    let next := bindContext g C page z y i a
    Positive Ξ (.unary .succ w) next (up page) src (descend pos)
      (Matching.extend (up z) Recover.fresh) (localTuple y) (.unary .succ i) a ×
    Row Ξ (.unary .succ w) next (raisedGoal C) := by
  let E := Maximal.existsCode (Path.ArithmeticRead.Logic.Machine.body a y)
  let M := linksAt (numbers z) y i
  let P := covers page a
  let D := Path.ArithmeticRead.Logic.Machine.body a y
  let child := Bounds.childBound h.scope
  have he := exOk (bodyValid h.tuple child)
  have hm := Matching.linksOk i (Matching.ready h.frame h.tuple)
  have hp := coversOk h.pageOk a
  have base := extendEnv he (extendEnv hc (extendEnv hm (extendEnv hp h.ctx)))
  have ctx := insideValid base h.tuple child
  have eq := (extendShift (Δ := Ξ) E (cons C (cons M (cons P g)))).eqTrans
    (mapTwo .nodeCode (.refl _) ((extendShift C (cons M (cons P g))).eqTrans
      (mapTwo .nodeCode (.refl _) ((extendShift M (cons P g)).eqTrans
        (mapTwo .nodeCode (.refl _) (extendShift P g))))))
  have j := mapTwo .nodeCode (.refl D) eq
  have ext := (mapTwo Context.valid j.symmEq (.refl _)).eqTrans ctx
  have old := underPrefix (g := cons (raisedGoal P) (outerCtx g))
    [D,raisedGoal E,raisedGoal C] ext (Lifting.weaken hm)
  have price := underPrefix (g := outerCtx g) [D,raisedGoal E,raisedGoal C,raisedGoal M]
    ext (Lifting.weaken hp)
  let m := (Row.context ⟨_,old⟩ j.symmEq).cast (copyMatching z y i)
  let p := (Row.context ⟨_,price⟩ j.symmEq).cast (copyCoverage page a)
  have hz := Instancing.shiftOk h.frame
  have hy := Instancing.shiftOk h.tuple
  have fresh := freshOk (Δ := Ξ) w
  exact ⟨⟨ctx,Matching.extendedOk hz fresh,localTupleOk h.tuple,child,
    Matching.Rebuild.extendAll ctx hz hy fresh m,fromPremise base h.tuple child,
    Instancing.shiftOk h.pageOk,p,
    AnswerCode.Route.Enumeration.child h.located (AnswerCode.Route.Enumeration.binder a)⟩,
    Template.denialAt ctx (Lifting.weaken hc)⟩

def closeBinder (h : Positive Ξ w g page src pos z y i (cons (.numeral 3) a))
    (hc : Proof Ξ (well w C)) (control : Row Ξ w g C)
    (bad : HistoryRow L Ξ (.unary .succ w) (bindContext g C page z y i a) bottom) :
    HistoryRow L Ξ w g bottom := by
  have hp := coversOk h.pageOk a
  have hm := Matching.linksOk i (Matching.ready h.frame h.tuple)
  let outer := fromEnv (extendEnv hc (extendEnv hm (extendEnv hp h.ctx)))
  let no := HistoryRow.denyExists outer (bodyValid h.tuple (Bounds.childBound h.scope)) bad
  let pay := underBinder h.ctx h.pageOk h.scope h.fuel
  let yes := h.asserted.cast (readExists y h.scope)
  exact (((no.discharge.discharge.discharge.apply (pay.history L)).apply
    (h.matching.history L)).apply (control.history L)).apply (yes.history L)

end Positive

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
