import TimeTravelZF.CertificateSessionMinimumSeedScannerEnginePosition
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
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open TupleCode (first rest blocks run down stack)
open Sequence (state before backAt returning)
variable {u : Term n}

def moveCurrent (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (current d b c i) (current d b c j)) :=
  mapOne tailP (mapOne headP (mapOne headP (mapTwo (run down) e (.refl _))))

def movePosition (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (position d b c i) (position d b c j)) :=
  moveMember (mapTwo blocks (mapTwo .sub (.refl d) e) (.refl b)) (moveCurrent e)

def positionAt (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position d b c .zero))
    (lt : Proof Δ (Internal.lower d j)) : Row Δ (.unary .succ d) g (position d b c j) := by
  let H := Formula.eq j (.unary .succ (.unary .pred j))
  have pos : Proof (H :: Δ) H := assumeEq
  let r := nextPosition (PRA.under H env) (PRA.under H ready)
    (TreeScan.replaceBound (.refl _) pos (PRA.under H lt))
  let l : Row (.eq j .zero :: Δ) (.unary .succ d) g (position d b c .zero) :=
    ⟨_,PRA.under _ base.check⟩
  let a := l.cast (movePosition (j := j) (Proof.symmEq assumeEq))
  let z := r.cast (movePosition pos.symmEq)
  refine ⟨.ternary .ifZero j a.code z.code, casesOf (zeroCases j) ?_ ?_⟩
  · exact (mapOne (course Base.proofStep)
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))).eqTrans a.check
  · exact (mapOne (course Base.proofStep)
      ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans (succBranch _ _ _))).eqTrans z.check

def reverseEq (h : Proof Δ (returning d b c t i))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    let z := state d b c (.binary .sub d (.unary .succ i))
    Proof Δ (.eq (first (backAt d b c t (.unary .succ i)))
      (TupleCode.combine (TupleCode.input z) (TupleCode.body z) (TupleCode.ctx z)
        (first (backAt d b c t i)))) := by
  intro z
  let j := Term.binary .sub d (.unary .succ i)
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run down) (posDiff lt) (.refl _))))).eqTrans (Sequence.stackNext d b c j))
  have step := (Sequence.next (Δ := Δ) TupleCode.back i (cons t (stack (state d b c d)))).eqTrans
    (Sequence.backEq _)
  have v := Sequence.headEq a
  exact (Sequence.headEq step).eqTrans (exprMove (equalFour (Sequence.headEq v)
    (Sequence.headEq (Sequence.restEq v)) (Sequence.restEq (Sequence.restEq v)) (.refl _))
      (Tuple.bind (.var 0) (.var 1) (.var 2) (.var 3)))

def moveRead (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (read u a c) (read u b d)) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (mapTwo .nodeCode f (.refl _)))))) (.refl _)

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
