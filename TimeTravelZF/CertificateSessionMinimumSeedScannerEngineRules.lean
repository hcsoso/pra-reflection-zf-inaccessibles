import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineIntro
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
variable {n : Nat} {Δ : List (Formula n)} {D : Term 2}

def unpackLaw (a b g l : Term 6) :
    Proof [] (.imp (present g (targetJoin a b))
      (.imp (.eq (TreeScan.ctx l) (push a (push b g))) (.imp (.eq (.var 4) .one)
        (.eq (.ternary unpackRule (unaryCell 3 (.binary .pairCode a b) g l) (.var 4) (.var 5)) .one)))) := by
  let v := Term.binary .pairCode a b
  refine .impIntro (.impIntro (.impIntro ?_))
  exact (unaryTest 3 unpackP bothP (unaryCell 3 v g l) v g l (.var 4) (.var 5)
    (targetJoin a b) (push a (push b g)) (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) (unpackEq _ _)
    ((TreeScan.bothEq _ _).eqTrans (mapTwo .nodeCode (pairFields.left a b)
      (mapTwo .nodeCode (pairFields.right a b) (.refl _))))).intro
    (.conjIntro (.refl _) (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def witnessLaw (a g l : Term 6) :
    Proof [] (.imp (present g (tagTerm 10 a))
      (.imp (.eq (TreeScan.ctx l) (push a (imageOf Commute.targetLift g))) (.imp (.eq (.var 4) .one)
        (.eq (.ternary witnessRule (unaryCell 6 a g l) (.var 4) (.var 5)) .one)))) := by
  let σ := Scan.slots a g
  refine .impIntro (.impIntro (.impIntro ?_))
  exact (unaryTest 6 (fixed 10 (.proj 0)) witnessChild (unaryCell 6 a g l) a g l (.var 4) (.var 5)
    (tagTerm 10 a) (push a (imageOf Commute.targetLift g)) (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) (fixedEq 10 (.equation (.proj 0 σ)))
    (binaryComp .nodeCode _ _ σ (.equation (.proj 0 σ))
      (unaryComp (imageP Commute.targetLift) _ σ (.equation (.proj 1 σ))))).intro
    (.conjIntro (.refl _) (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def unpackAt (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hc : Proof Γ (expression W C)) (hd : Proof Γ (expression W D))
    (pos : Row Γ W G (Pattern.form (direct (four A B C D)) (present (.var 2) (targetJoin (.var 0) (.var 1)))))
    (child : Row Γ W G (reads (ScannerCode.scanner U) D
      (Pattern.expr (four A B C D) (push (.var 0) (push (.var 1) (.var 2)))))) :
    Row Γ W G (reads (ScannerCode.scanner U)
      (Pattern.expr (four A B C D) (unaryCell 3 (.binary .pairCode (.var 0) (.var 1)) (.var 2) (.var 3))) C) := by
  have ok := fourOk ha hb hc hd
  have a := Pattern.exprProof _ ok (.binary .pairCode (.var 0) (.var 1))
  have c := Pattern.exprProof _ ok (push (.var 0) (push (.var 1) (.var 2)))
  refine closeCell 3 ctx (SeedSymbols.scanner u) a hc hd c child ?_
  intro X Y Z hx hy hz e h
  let r := pass ctx ok hy hz (law := unpackLaw (.var 0) (.var 1) (.var 2) (.var 3))
  exact unpack ctx hx hy hz u (r pos e h)

def witnessAt (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hc : Proof Γ (expression W C)) (hd : Proof Γ (expression W D))
    (pos : Row Γ W G (Pattern.form (direct (four A A C D)) (present (.var 2) (tagTerm 10 (.var 0)))))
    (child : Row Γ W G (reads (ScannerCode.scanner U) D
      (Pattern.expr (four A A C D) (push (.var 0) (imageOf Commute.targetLift (.var 2)))))) :
    Row Γ W G (reads (ScannerCode.scanner U) (cell 6 A C D) C) := by
  have ok := fourOk ha ha hc hd
  have c := Pattern.exprProof _ ok (push (.var 0) (imageOf Commute.targetLift (.var 2)))
  refine closeCell 6 ctx (SeedSymbols.scanner u) ha hc hd c child ?_
  intro X Y Z hx hy hz e h
  let r := pass ctx ok hy hz (law := witnessLaw (.var 0) (.var 2) (.var 3))
  exact witness ctx hx hy hz u (r pos e h)

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
