import TimeTravelZF.CertificateArchiveBranch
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


namespace State

def left (d : State Δ w g k r u f x c z y i (split (.numeral 2) a b)) : State Δ w (branch k r g u (first f) (first x) (first c) z y i a)
    k r u (first f) (first x) (first c) z y i a :=
  (d.archive.both (needLive d.denial.scope)).1.assumeBranch d.denial.tuple
    (Bounds.splitAt (Bounds.andArity a b) d.denial.scope).conjLeft

def right (d : State Δ w g k r u f x c z y i (split (.numeral 2) a b)) : State Δ w (branch k r g u (second f) (second x) (second c) z y i b)
    k r u (second f) (second x) (second c) z y i b :=
  (d.archive.both (needLive d.denial.scope)).2.assumeBranch d.denial.tuple
    (Bounds.splitAt (Bounds.andArity a b) d.denial.scope).conjRight

def combine (d : State Δ w g k r u f x c z y i (split (.numeral 2) a b))
    (l : HistoryRow L Δ w (branch k r g u (first f) (first x) (first c) z y i a) bottom)
    (m : HistoryRow L Δ w (branch k r g u (second f) (second x) (second c) z y i b) bottom) :
    HistoryRow L Δ w g bottom := by
  let h := d.denial
  let out := d.archive.both (needLive h.scope)
  let no := h.denied.cast (pairMove 3 (truthAnd y h.scope) (.refl bottom))
  let pair := pairLaw h.ctx (truthValid (a := a) h.tuple) (truthValid (a := b) h.tuple)
  let p := out.1.recover h.tuple h.matching l
  let q := out.2.recover h.tuple h.matching m
  exact (no.history L).apply (((pair.history L).apply p).apply q)

def child (s : State Δ w g k r u f x c z y i (cons (.numeral 3) a)) :
    State Δ w g k r (Matching.extend u (first x)) (tail f) (second x) (first c)
      (Matching.extend z (first x)) (Path.packed (first x) y) (.unary .succ i) a :=
  ⟨s.archive.child (needLive s.denial.scope),s.denial.witness (firstOk s.archive.payload)⟩

end State
end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive