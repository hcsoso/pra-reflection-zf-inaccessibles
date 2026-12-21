import TimeTravelZF.CertificatePageBranch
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

def left (d : Funded Ξ w g C page src pos k r u f x c z y i (split (.numeral 2) a b)) :
    Funded Ξ w (extended k r g C page u (first f) (first x) (first c) z y i a)
      C page src (descend pos) k r u (first f) (first x) (first c) z y i a :=
  enter (d.archive.both (needLive d.denial.scope)).1 d.denial.tuple
    (Bounds.splitAt (Bounds.andArity a b) d.denial.scope).conjLeft
    d.pageOk d.controlOk (AnswerCode.Route.Enumeration.leftChild d.located)

def right (d : Funded Ξ w g C page src pos k r u f x c z y i (split (.numeral 2) a b)) :
    Funded Ξ w (extended k r g C page u (second f) (second x) (second c) z y i b)
      C page src (.binary .add (descend pos) (extent a))
      k r u (second f) (second x) (second c) z y i b :=
  enter (d.archive.both (needLive d.denial.scope)).2 d.denial.tuple
    (Bounds.splitAt (Bounds.andArity a b) d.denial.scope).conjRight
    d.pageOk d.controlOk (AnswerCode.Route.Enumeration.rightChild d.located)

def combine (d : Funded Ξ w g C page src pos k r u f x c z y i (split (.numeral 2) a b))
    (l : HistoryRow L Ξ w (extended k r g C page u (first f) (first x) (first c) z y i a) bottom)
    (m : HistoryRow L Ξ w (extended k r g C page u (second f) (second x) (second c) z y i b) bottom) :
    HistoryRow L Ξ w g bottom := by
  let h := d.denial
  let out := d.archive.both (needLive h.scope)
  let paid := underPair h.ctx d.pageOk h.scope d.fuel
  let no := h.denied.cast (pairMove 3 (truthAnd y h.scope) (.refl bottom))
  let pair := pairLaw h.ctx (truthValid (a := a) h.tuple) (truthValid (a := b) h.tuple)
  let p := leave out.1 h.tuple h.matching d.pageOk d.controlOk d.control paid.1 l
  let q := leave out.2 h.tuple h.matching d.pageOk d.controlOk d.control paid.2 m
  exact (no.history L).apply (((pair.history L).apply p).apply q)

def child (s : Funded Ξ w g C page src pos k r u f x c z y i (cons (.numeral 3) a)) :
    Funded Ξ w g C page src (descend pos) k r (Matching.extend u (first x)) (tail f) (second x)
      (first c) (Matching.extend z (first x)) (Path.packed (first x) y) (.unary .succ i) a :=
  ⟨s.toState.child,s.pageOk,s.controlOk,s.control,
    underBinder s.denial.ctx s.pageOk s.denial.scope s.fuel,
    AnswerCode.Route.Enumeration.child s.located (AnswerCode.Route.Enumeration.binder a)⟩

end Funded

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
