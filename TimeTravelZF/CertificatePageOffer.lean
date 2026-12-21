import TimeTravelZF.CertificatePageStart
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

namespace Funded
variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}

open Admission.Verify.Issue (available unaryArgs)
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.RankRead (grade)
open TreeScan.Travel.Denials (rank)
open TreeScan.Travel.Funding (required)
open Path.ArithmeticRead.Logic.Machine (truth)

def refund : Proof (n := 3) [] (.imp (lower (.var 2) (required (.var 1)))
    (lower (.var 2) (rank (.var 1)))) :=
  .impIntro (withinPrev (.logical (.premise .zero)))

structure Offer (Ξ : List (Formula 2)) (w g C page src pos : Term 2)
    (k : Nat) (r : Fin 6 → Term 2) (u f x c z y i a : Term 2) where
  ctx : Proof Ξ (envOk w g)
  tuple : Proof Ξ (expression w y)
  scope : Proof Ξ (inForm i a)
  located : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue src) pos a)
  pageOk : Proof Ξ (expression w page)
  controlOk : Proof Ξ (well w C)
  control : Row Ξ w g C
  reserved : Row Ξ w g (bound (available page) (successorCode (grade (value a))))
  fuel : Row Ξ w g (covers page a)
  target : Row Ξ w g (reply k r u f x c z a)
  positive : Row Ξ w g (Path.ArithmeticRead.Logic.Machine.truth a y)

def negative (d : Funded Ξ w g C page src pos k r u f x c z y i (cons .one a)) :
    Offer Ξ w g C page src (descend pos) k r u f x c z y i a := by
  let h := d.denial
  let out := d.archive.negative h
  let pay := reserveChild h.ctx d.pageOk h.scope d.fuel
  let rule := Template.Standard.applyFixed (directValid (unaryArgs d.pageOk (cons .one a) a))
    (fromEnv h.ctx) refund
  exact ⟨h.ctx,h.tuple,Bounds.transport (Bounds.negativeArity a) h.scope,
    AnswerCode.Route.Enumeration.child d.located (AnswerCode.Route.Enumeration.negative a),
    d.pageOk,d.controlOk,d.control,pay,
    ⟨_,applyRow h.ctx (coversOk d.pageOk a) rule.check pay.check⟩,out.1,out.2⟩

end Funded

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
