import TimeTravelZF.CertificatePageOffer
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

def cast (s : Funded Ξ w g C page src pos k r u f x c z y i a)
    (e : Proof Ξ (.eq a b)) : Funded Ξ w g C page src pos k r u f x c z y i b :=
  ⟨s.toState.cast e,s.pageOk,s.controlOk,s.control,
   s.fuel.cast (SourceProgram.Checked.RankRead.Build.rightMove
     (Path.unaryMove gradeCode (valueMove e)) _),
   AnswerCode.Route.Enumeration.positionMove e (.refl _) s.located⟩

def trim (s : Funded Ξ w g C page src pos k r u f x c z y i a) :
    Funded Ξ w g C page src pos k r u f x c z y (Path.ArithmeticRead.Logic.Machine.Denied.arity a) a :=
  ⟨s.toState.trim,s.pageOk,s.controlOk,s.control,s.fuel,s.located⟩

end Funded

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
