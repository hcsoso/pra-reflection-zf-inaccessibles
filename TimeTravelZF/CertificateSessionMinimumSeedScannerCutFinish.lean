import TimeTravelZF.CertificateSessionMinimumSeedScannerCutAlign
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 160000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Cut
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open ScannerCode (fixedP)
open Transfer Aux Aux.Replay
open RootCut (four)
open Safe (hit)
variable {Γ : List (Formula 2)} {W G A B C D X Y : Term 2}

def finish (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (symbolOk (.numeral 3) X))
    {σ : Fin 4 → Term 2} (ok : ∀ i, Proof Γ (expression W (σ i)))
    (l : Row Γ W G (reads (ScannerCode.scanner X) (σ 2) (Pattern.expr σ leftCtx)))
    (r : Row Γ W G (reads (ScannerCode.scanner X) (σ 3) (Pattern.expr σ rightCtx))) :
    Row Γ W G (reads (ScannerCode.scanner X) (Pattern.expr σ staticCell) (σ 1)) := by
  have h := SeedSymbols.scanner hx
  have x := Pattern.exprProof σ ok staticCell
  have u : Proof Γ (expression W unitCode) := Pattern.exprProof _ (fun i => Fin.elim0 i) .one
  have z := validRead h x (ok 1)
  have imp := arrowOk (arrowOk (Safe.hitOk (fixedSymbol cutRule) x u u) (Safe.hitOk h x u u)) z
  have need := arrowOk (validRead h (ok 3) (Pattern.exprProof σ ok rightCtx)) imp
  have p := proof ctx h ok
  have a := applyRow ctx need p.check l.check
  have b := applyRow ctx imp a r.check
  exact ⟨_,applyRow ctx z b (arrowReader ctx x u u hx).check⟩

def widthLaw (σ : Fin 4 → Term n) :=
  let y := cutCell (σ 0) (σ 1) (σ 2) (σ 3)
  Formula.imp (TreeScan.Travel.Agreement.ObjectWalk.DiagonalRead.accepts .zero (σ 0))
    (.imp (TreeScan.Travel.Agreement.WidthScan.valid (σ 2) .zero)
      (.imp (TreeScan.Travel.Agreement.WidthScan.valid (σ 3) .zero)
        (TreeScan.Travel.Agreement.WidthScan.valid y .zero)))

def widthProof : Proof [] (widthLaw (Term.var (n := 4))) :=
  .impIntro (.impIntro (.impIntro (TreeScan.Travel.Agreement.WidthScan.cut
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

open TreeScan.Travel.Agreement

def widthFinish (ctx : Proof Γ (envOk W G)) {σ : Fin 4 → Term 2} (ok : ∀ i, Proof Γ (expression W (σ i)))
    (p : Row Γ W G (Pattern.form (direct σ) (ObjectWalk.DiagonalRead.accepts .zero (.var 0))))
    (l : Row Γ W G (Pattern.form (direct σ) (WidthScan.valid (.var 2) .zero)))
    (r : Row Γ W G (Pattern.form (direct σ) (WidthScan.valid (.var 3) .zero))) :
    Row Γ W G (Pattern.form (direct σ) (WidthScan.valid staticCell .zero)) := by
  let v := directValid ok
  have y := Pattern.formProof v.valid (WidthScan.valid staticCell .zero)
  have z := arrowOk (Pattern.formProof v.valid (WidthScan.valid (.var 3) .zero)) y
  have a := arrowOk (Pattern.formProof v.valid (WidthScan.valid (.var 2) .zero)) z
  have h := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv ctx) widthProof
  exact ⟨_,applyRow ctx y (applyRow ctx z (applyRow ctx a h.check p.check) l.check) r.check⟩
end Cut
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
