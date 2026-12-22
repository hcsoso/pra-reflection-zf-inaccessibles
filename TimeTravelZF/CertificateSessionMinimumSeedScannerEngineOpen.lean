import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineRules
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

open TreeScan Lowering
variable {D : Term 2}
def start (a b g : Term 4) := push (joinCode 9 a b) (imageOf Commute.targetLift g)
def need (a b g : Term 4) := present g (tagTerm 10 (joinCode 9 a b))

def joinAt (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hc : Proof Γ (expression W C)) (hd : Proof Γ (expression W D))
    (pos : Row Γ W G (Pattern.form (direct (four A B C D)) (need (.var 0) (.var 1) (.var 2))))
    (child : Row Γ W G (reads (ScannerCode.scanner U) D
      (Pattern.expr (four A B C D) (Tuple.context (.var 0) (.var 1) (.var 2))))) :
    Row Γ W G (reads (ScannerCode.scanner U)
      (Pattern.expr (four A B C D) (Tuple.openCell (.var 0) (.var 1) (.var 2) (.var 3))) C) := by
  let σ := four A B C D
  have ok := fourOk ha hb hc hd
  let g := start (.var 0) (.var 1) (.var 2)
  let both := joinCode 9 (.var (n := 4) 0) (.var 1)
  let n := unaryCell 3 (.binary .pairCode (.var 0) (.var 1)) g (.var 3)
  have e : Proof [] (present g both) := presentHead _ _
  let y := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) e
  let r := unpackAt ctx u ha hb (Pattern.exprProof σ ok g) hd y child
  exact witnessAt ctx u (Pattern.exprProof σ ok both) hc (Pattern.exprProof σ ok n) pos r

def widthLaw (a b g l d : Term 4) :
    Proof [] (.imp (WidthScan.valid l (.unary .succ d)) (WidthScan.valid (Tuple.openCell a b g l) d)) :=
  .impIntro (WidthScan.witness (WidthScan.unpack (.logical (.premise .zero))))

def widthAt (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hc : Proof Γ (expression W C)) (hd : Proof Γ (expression W D))
    (child : Row Γ W G (Pattern.form (direct (four A B C D)) (WidthScan.valid (.var 3) .one))) :
    Row Γ W G (Initial.widthCode
      (Pattern.expr (four A B C D) (Tuple.openCell (.var 0) (.var 1) (.var 2) (.var 3)))) := by
  let v := directValid (fourOk ha hb hc hd)
  let p := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv ctx)
    (widthLaw (.var 0) (.var 1) (.var 2) (.var 3) .zero)
  let y := Pattern.formProof v.valid (WidthScan.valid
    (Tuple.openCell (.var 0) (.var 1) (.var 2) (.var 3)) .zero)
  exact ⟨_,applyRow ctx y p.check child.check⟩

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
