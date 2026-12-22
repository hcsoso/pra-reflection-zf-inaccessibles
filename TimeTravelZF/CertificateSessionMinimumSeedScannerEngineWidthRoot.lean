import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthBlock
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
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

namespace Trace
open ObjectWalk.DiagonalRead (accepts)


open Quote.Embed (render)
open ObjectWalk.DiagonalRead (widthTest openBinder)
open Script.Counter (block)

def rootAccepted (k : Nat) (u : Term 2) (ctx : Proof hypotheses (envOk width G))
    (src : Row hypotheses width G (Uniform.source k)) :
    Row hypotheses width G (fits (render RootCut.target) (number .zero)) := by
  let v := Initial.inputs k u
  let ok := Initial.valid k u
  let h := Safe.oldAccept k ctx (ok 0) (ok 1) (ok 2) (ok 3) (src.cast (Initial.sourceEq k u))
  let r := (congrArg (Row hypotheses width G) (fitsEq v (rendered (.var 1)) .zero)).mpr h
  rw [← renderedAt] at r
  exact r.cast (moveFits (.refl _) (Quote.quoteZero (xs := v)).symmEq)


def firstWidth (v : Fin 4 → Term 2) (ctx : Proof hypotheses (envOk width G))
    (ok : ∀ j, Proof hypotheses (expression width (v j))) (q : Row hypotheses width G (Unary.compareAt v))
    (h : Row hypotheses width G (fits (render (v 3)) (number .zero))) :
    Row hypotheses width G (fits (render (v 1)) (number .one)) := by
  have law : Proof (n := 4) [] (.imp (.eq (rendered (.var 3)) (rendered (block (.var 0) (.var 1))))
      (.imp (accepts .zero (rendered (.var 3))) (accepts .one (rendered (.var 1))))) :=
    .impIntro (.impIntro (right (change (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  have r := (congrArg (Row hypotheses width G) (fitsEq v (rendered (.var 3)) .zero)).mp
    (by rw [← renderedAt]; exact h.cast (moveFits (.refl _) (Quote.quoteZero (xs := v))))
  let t := liftTwo ctx ok law q r
  let l := (congrArg (Row hypotheses width G) (fitsEq v (rendered (.var 1)) .one)).mpr t
  rw [← renderedAt] at l
  have e : Proof hypotheses (.eq (number .one) (Pattern.expr v .one)) := by
    have z := Quote.quoteZero (Δ := hypotheses) (xs := v)
    have q := Carry.exprMove (v := fun _ : Fin 1 => number (.zero (n := 2)))
      (z := fun _ : Fin 1 => Pattern.expr v .zero) (fun _ => z) (.unary .succ (.var 0))
    have f : Proof hypotheses (.eq (number .one) (Carry.upOne (Pattern.expr v .zero))) :=
      (Carry.numberSucc .zero).eqTrans q
    rw [nextAt] at f
    exact f
  exact l.cast (moveFits (.refl _) e.symmEq)


end Trace
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
