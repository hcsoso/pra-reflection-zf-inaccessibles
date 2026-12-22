import TimeTravelZF.CertificateSessionMinimumSeedWalkConnectives
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

def sameStep (h : Inputs Δ (wide m) g r s u v (target d))
    (ok : Proof Δ (inForm (Descent.room m d) (cons .zero (split (.numeral 0) x y))))
    (l : Row Δ (wide m) g (TermLink.goal d u v x)) (t : Row Δ (wide m) g (TermLink.goal d u v y)) :
    Row Δ (wide m) g (goal r s u v d (cons .zero (split (.numeral 0) x y))) := by
  have inside := Bounds.transport (Bounds.atomicArity _) ok
  have k := Bounds.splitAt (Bounds.sameArity x y) inside
  have a := raiseOk (termProof m d k.conjLeft)
  have b := raiseOk (termProof m d k.conjRight)
  have p := raiseOk (formProof m d ok)
  have src := sourceEq h.ctx p (dyadic 6 ((atomEq _ d).eqTrans (sameEq x y d)))
  have ax := SourceProgram.Checked.runOk (wide m) (SourceProgram.Checked.quotedOk (needLive k.conjLeft))
  have by' := SourceProgram.Checked.runOk (wide m) (SourceProgram.Checked.quotedOk (needLive k.conjRight))
  exact sameRow h a ax b by' p (valueOk _ _) src
    (SourceProgram.Checked.equalRow (fromEnv h.ctx) (needLive ok)) l t

def lessStep (h : Inputs Δ (wide m) g r s u v (target d))
    (ok : Proof Δ (inForm (Descent.room m d) (cons .zero (split (.numeral 1) x y))))
    (l : Row Δ (wide m) g (TermLink.goal d u v x)) (t : Row Δ (wide m) g (TermLink.goal d u v y)) :
    Row Δ (wide m) g (goal r s u v d (cons .zero (split (.numeral 1) x y))) := by
  have inside := Bounds.transport (Bounds.atomicArity _) ok
  have k := Bounds.splitAt (Bounds.lessArity x y) inside
  have a := raiseOk (termProof m d k.conjLeft)
  have b := raiseOk (termProof m d k.conjRight)
  have p := raiseOk (formProof m d ok)
  have src := sourceEq h.ctx p (dyadic 7 ((atomEq _ d).eqTrans (smallerEq x y d)))
  have ax := SourceProgram.Checked.runOk (wide m) (SourceProgram.Checked.quotedOk (needLive k.conjLeft))
  have by' := SourceProgram.Checked.runOk (wide m) (SourceProgram.Checked.quotedOk (needLive k.conjRight))
  exact lessRow h a ax b by' p (valueOk _ _) src
    (SourceProgram.Checked.lessRow (fromEnv h.ctx) (needLive ok)) l t

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
