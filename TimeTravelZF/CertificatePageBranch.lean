import TimeTravelZF.CertificatePageBank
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

/-- A branch keeps the controller premise and the payment below its local assumptions. -/
def extended (k : Nat) (r : Fin 6 → Term 2) (g C page u f x c z y i a : Term 2) :=
  branch k r (cons (covers page a) (cons C g)) u f x c z y i a

structure Funded (Ξ : List (Formula 2)) (w g C page src pos : Term 2)
    (k : Nat) (r : Fin 6 → Term 2) (u f x c z y i a : Term 2)
    extends State Ξ w g k r u f x c z y i a where
  pageOk : Proof Ξ (expression w page)
  controlOk : Proof Ξ (well w C)
  control : Row Ξ w g C
  fuel : Row Ξ w g (covers page a)
  located : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue src) pos a)

namespace Funded
variable {w g u f x c z y i a b : Term 2} {r : Fin 6 → Term 2}

def enter (d : Ready Ξ w g k r u f x c z a)
    (hy : Proof Ξ (expression w y)) (ha : Proof Ξ (inForm i a))
    (hp : Proof Ξ (expression w page)) (hc : Proof Ξ (well w C))
    (whereAt : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue src) pos a)) :
    Funded Ξ w (extended k r g C page u f x c z y i a) C page src pos
      k r u f x c z y i a := by
  let P := covers page a
  let E := entry k r u f x c z (value a)
  let L := linksAt (numbers z) y i
  let D := Assembly.neg (testAt a y)
  have pay := coversOk hp a
  have ctx := extendEnv d.checked (extendEnv pay (extendEnv hc d.ctx))
  let h := Challenge.branch ctx d.receiver hy ha
  have old := underPrefix (g := cons P (cons C g)) [D,L] h.ctx d.checked
  have saved := underPrefix (g := cons C g) [D,L,E] h.ctx pay
  have premise := underPrefix (g := g) [D,L,E,P] h.ctx hc
  exact ⟨⟨⟨d.toValid,h.ctx,⟨_,old⟩⟩,h⟩,hp,hc,⟨_,premise⟩,⟨_,saved⟩,whereAt⟩

def leave (d : Ready Ξ w g k r u f x c z a)
    (hy : Proof Ξ (expression w y)) (link : Row Ξ w g (linksAt (numbers z) y i))
    (hp : Proof Ξ (expression w page)) (hc : Proof Ξ (well w C))
    (control : Row Ξ w g C) (paid : Row Ξ w g (covers page a))
    (p : HistoryRow L Ξ w (extended k r g C page u f x c z y i a) bottom) :
    HistoryRow L Ξ w g (testAt a y) := by
  have ctx := extendEnv (Matching.linksOk i (Matching.ready d.receiver hy))
    (extendEnv d.checked (extendEnv (coversOk hp a) (extendEnv hc d.ctx)))
  let out := HistoryRow.byContradiction ctx (truthValid (a := a) hy) p
  let root := out.discharge.discharge.discharge.discharge
  exact (((root.apply (control.history L)).apply (paid.history L)).apply
    (d.found.history L)).apply (link.history L)

end Funded

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
