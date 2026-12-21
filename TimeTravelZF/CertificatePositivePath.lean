import TimeTravelZF.CertificateCleanIssue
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

structure Positive (Ξ : List (Formula 2)) (w g page src pos z y i a : Term 2) where
  ctx : Proof Ξ (envOk w g)
  frame : Proof Ξ (expression w z)
  tuple : Proof Ξ (expression w y)
  scope : Proof Ξ (inForm i a)
  matching : Row Ξ w g (linksAt (numbers z) y i)
  asserted : Row Ξ w g (testAt a y)
  pageOk : Proof Ξ (expression w page)
  fuel : Row Ξ w g (covers page a)
  located : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue src) pos a)

def Funded.beginReply (d : Funded Ξ w g C page src pos k r u f x c z y i (cons .one a)) :
    Positive Ξ w g page src (descend pos) z y i a := by
  let o := d.negative
  exact ⟨o.ctx,d.denial.frame,o.tuple,o.scope,d.denial.matching,o.positive,o.pageOk,o.fuel,o.located⟩

namespace Positive

def trim (h : Positive Ξ w g page src pos z y i a) :
    Positive Ξ w g page src pos z y (Path.ArithmeticRead.Logic.Machine.Denied.arity a) a :=
  ⟨h.ctx,h.frame,h.tuple,exactWidth h.scope,
    Matching.suffix (Matching.ready h.frame h.tuple) h.ctx h.matching (fits h.scope),
    h.asserted,h.pageOk,h.fuel,h.located⟩

def cast (h : Positive Ξ w g page src pos z y i a) (e : Proof Ξ (.eq a b)) :
    Positive Ξ w g page src pos z y i b :=
  ⟨h.ctx,h.frame,h.tuple,Bounds.transport (mapOne ArityProgram.formulaArity e) h.scope,
    h.matching,h.asserted.cast (truthMove e (.refl _)),h.pageOk,
    h.fuel.cast (SourceProgram.Checked.RankRead.Build.rightMove
      (Path.unaryMove gradeCode (valueMove e)) _),
    AnswerCode.Route.Enumeration.positionMove e (.refl _) h.located⟩

def both (h : Positive Ξ w g page src pos z y i (split (.numeral 2) a b)) :
    Positive Ξ w g page src (descend pos) z y i a ×
    Positive Ξ w g page src (.binary .add (descend pos) (extent a)) z y i b := by
  let law := h.asserted.cast (truthAnd y h.scope)
  let ok := Bounds.splitAt (Bounds.andArity a b) h.scope
  let pay := underPair h.ctx h.pageOk h.scope h.fuel
  exact ⟨⟨h.ctx,h.frame,h.tuple,ok.conjLeft,h.matching,law.left h.ctx (truthValid h.tuple),
      h.pageOk,pay.1,AnswerCode.Route.Enumeration.leftChild h.located⟩,
    ⟨h.ctx,h.frame,h.tuple,ok.conjRight,h.matching,law.right h.ctx (truthValid h.tuple),
      h.pageOk,pay.2,AnswerCode.Route.Enumeration.rightChild h.located⟩⟩

def challenge (h : Positive Ξ w g page src pos z y i (cons .one a)) :
    Challenge Ξ w g z y i a :=
  ⟨h.ctx,h.frame,h.tuple,Bounds.transport (Bounds.negativeArity a) h.scope,
    h.matching,h.asserted.cast (truthNeg y h.scope)⟩

end Positive

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
