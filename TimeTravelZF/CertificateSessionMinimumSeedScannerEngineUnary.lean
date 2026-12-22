import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 450000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open ScanTable
def recoverRule {S : Slot 2} (r : EntryRoom S) (q : Program 3) :
    let x := Term.var (n := 2) 0
    let y := Term.var (n := 2) 1
    Procedure S [TreeScan.provesAt q x y]
      (.conj (.eq (TreeScan.ctx x) y) (TreeScan.accepted q x)) := by
  let x := Term.var (n := 2) 0
  let y := Term.var (n := 2) 1
  exact (dataAt r.scan x y (.unary (TreeScan.scan q) x)).conjLeft.impElim
    (.chainEq r.scan.wide (.small r.scan.wide (Dynamic.Session.UnaryRead.evaluate q x y).symmEq)
      (.logical (.premise .zero)))

def recover (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (hx : Proof Γ (expression W X)) (hy : Proof Γ (expression W Y))
    (h : Row Γ W G (reads U X Y)) :
    Row Γ W G (Safe.context X Y) × Row Γ W G (chosen U X) := by
  let S := entrySlot U
  let p := Slot.marker S.arity
  have e : S.compiled Γ U p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have cap : EntryRoom S := entrySpace.fits _ (Nat.le_refl _)
  let σ := Scan.slots X Y
  let v := directValid (xs := σ) (Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)))
  let law := recoverRule cap p
  let L := (Procedure.impIntro law.conjLeft).run (fun _ => u) v (ClaimCode.Path.fromEnv ctx)
  let R := (Procedure.impIntro law.conjRight).run (fun _ => u) v (ClaimCode.Path.fromEnv ctx)
  let l := Template.Row.cast L (pairMove 3 (readWord cap.check e X Y) (S.staticForm (direct σ) _ cap.ctx)).symmEq
  let r := Template.Row.cast R (pairMove 3 (readWord cap.check e X Y) (acceptedEq cap e σ 0)).symmEq
  have c := Pattern.formProof v.valid (.eq (TreeScan.ctx (.var 0)) (.var 1))
  exact (⟨_,applyRow ctx c l.check h.check⟩,⟨_,applyRow ctx (chosenOk u hx) r.check h.check⟩)

def witness (ctx : Proof Γ (envOk W G))
    (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B)) (c : Proof Γ (expression W C))
    (u : Proof Γ (symbolOk (.numeral 3) U))
    (p : Row Γ W G (hit (fixedP TreeScan.witnessRule) A B C)) :
    Row Γ W G (hit (ScannerCode.scanner U) A B C) := by
  have tail := SeedSymbols.either (fixedSymbol (Δ := Γ) TreeScan.unpackRule)
    (SeedSymbols.either (fixedSymbol (TreeScan.Keep.rule 2)) u)
  let t := Cut.left ctx a b c (fixedSymbol TreeScan.witnessRule) tail p
  exact (books ctx a b c transferBooks (derivations ctx a b c t)).yes

def unpack (ctx : Proof Γ (envOk W G))
    (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B)) (c : Proof Γ (expression W C))
    (u : Proof Γ (symbolOk (.numeral 3) U))
    (p : Row Γ W G (hit (fixedP TreeScan.unpackRule) A B C)) :
    Row Γ W G (hit (ScannerCode.scanner U) A B C) := by
  have tail := SeedSymbols.either (fixedSymbol (TreeScan.Keep.rule 2)) u
  let t := Cut.left ctx a b c (fixedSymbol TreeScan.unpackRule) tail p
  let s := Safe.wrap ctx a b c TreeScan.witnessRule t
  exact (books ctx a b c transferBooks (derivations ctx a b c s)).yes

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
