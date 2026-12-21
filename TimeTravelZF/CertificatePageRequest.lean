import TimeTravelZF.CertificatePackedRespond
import TimeTravelZF.CertificatePageDescent
import TimeTravelZF.CertificateArchiveAtoms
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


variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}


/-- The domain check for the archive recursion contains only numerical tests.
The five object deductions are recovered from the extended context. -/
structure Request (Ξ : List (Formula 2)) (w g C page src pos : Term 2)
    (k : Nat) (r : Fin 6 → Term 2) (u f x c z y i a : Term 2) where
  ctx : Proof Ξ (envOk w g)
  data : Valid Ξ w r u f x c z
  tuple : Proof Ξ (expression w y)
  scope : Proof Ξ (inForm i a)
  paid : Proof Ξ (expression w page)
  control : Proof Ξ (well w C)
  located : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue src) pos a)

def Request.start (q : Request Ξ w g C page src pos k r u f x c z y i a) :
    Funded Ξ w (extended k r g C page u f x c z y i a) C page src pos k r u f x c z y i a := by
  let P := covers page a
  let E := entry k r u f x c z (value a)
  let M := linksAt (numbers z) y i
  let D := Assembly.neg (testAt a y)
  have checked : Proof Ξ (well w E) :=
    Pattern.formProof (q.data.admit (valueOk a w) (valueOk a w) (valueOk a w)).valid (Laws.input k)
  have pay := coversOk q.paid a
  have ctx := extendEnv checked (extendEnv pay (extendEnv q.control q.ctx))
  let h := Challenge.branch ctx q.data.receiver q.tuple q.scope
  have old := underPrefix (g := cons P (cons C g)) [D,M] h.ctx checked
  have saved := underPrefix (g := cons C g) [D,M,E] h.ctx pay
  have base := underPrefix (g := g) [D,M,E,P] h.ctx q.control
  exact ⟨⟨⟨q.data,h.ctx,⟨_,old⟩⟩,h⟩,q.paid,q.control,⟨_,base⟩,⟨_,saved⟩,q.located⟩

namespace Funded

def request (d : Funded Ξ w g C page src pos k r u f x c z y i a) :
    Request Ξ w g C page src pos k r u f x c z y i a :=
  ⟨d.denial.ctx,d.archive.toValid,d.denial.tuple,d.denial.scope,d.pageOk,d.controlOk,d.located⟩

def resume (d : Funded Ξ w g C page src pos k r u f x c z y i a)
    (p : HistoryRow L Ξ w (extended k r g C page u f x c z y i a) bottom) :
    HistoryRow L Ξ w g bottom :=
  (d.denial.denied.history L).apply
    (leave d.archive d.denial.tuple d.denial.matching d.pageOk d.controlOk d.control d.fuel p)

end Funded
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive