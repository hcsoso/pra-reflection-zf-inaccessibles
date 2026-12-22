import TimeTravelZF.CertificateSessionMinimumSeedWalkApply
import TimeTravelZF.CertificateSessionMinimumSeedDenotationShift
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

def goal (r s u v d x : Term n) :=
  linked r s u v (target d) (Walk.raised 1 (translated x d)) (value x)

def sourceEq (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (h : Proof Δ (.eq a b)) : Row Δ w g (equals a b) :=
  Row.cast ⟨_,reflRow ctx ha⟩ (pairMove 1 (.refl _) h)

def dyadic (j : Nat) (h : Proof Δ (.eq x (tag j (pair a b)))) :
    Proof Δ (.eq (Walk.raised 1 x)
      (standardTag j (pair (Walk.raised 1 a) (Walk.raised 1 b)))) :=
  (raiseMove h).eqTrans ((raiseTag _ _).eqTrans (standardMove j (raisePair _ _)))

def moveQF {j : Nat} {A : Formula j} {τ σ : Fin j → Term n} (q : QuantifierFree A)
    (h : ∀ i, Proof Δ (.eq (τ i) (σ i))) :
    Proof Δ (.eq (Pattern.form (direct τ) A) (Pattern.form (direct σ) A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq a b => exact pairMove 1 (Template.Alignment.expr h a) (Template.Alignment.expr h b)
  | .imp a b => exact pairMove 3 (moveQF (A := a) (by cases q; assumption) h) (moveQF (A := b) (by cases q; assumption) h)
  | .conj a b => exact pairMove 2 (moveQF (A := a) (by cases q; assumption) h) (moveQF (A := b) (by cases q; assumption) h)
  | .all _ => exact False.elim (by cases q)

def changeDepth (r s u v a b : Term n) (h : Proof Δ (.eq d e)) :
    Proof Δ (.eq (linked r s u v d a b) (linked r s u v e a b)) := by
  have l : ∀ i, Proof Δ (.eq (args r s u v d a b i) (args r s u v e a b i)) :=
    Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _)
      (Fin.cases h (Fin.cases (.refl _) (Fin.cases (.refl _) (fun j => Fin.elim0 j)))))))
  apply moveQF _ l
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.imp | apply QuantifierFree.eq

def wide (m : Term n) := Term.unary .succ (.unary .succ m)

def negStep (h : Inputs Δ (wide m) g r s u v (target d))
    (ok : Proof Δ (inForm (Descent.room m d) (cons .one x)))
    (l : Row Δ (wide m) g (goal r s u v d x)) :
    Row Δ (wide m) g (goal r s u v d (cons .one x)) := by
  have a := raiseOk (formProof m d (Bounds.transport (Bounds.negativeArity x) ok))
  have p := raiseOk (formProof m d ok)
  have src := sourceEq h.ctx p ((raiseMove (negEq x d)).eqTrans (raiseTag _ _))
  exact negativeRow h a (valueOk x _) p (valueOk _ _) src
    (SourceProgram.Checked.negRow (fromEnv h.ctx) (needLive ok)) l

def bindStep (h : Inputs Δ (wide m) g r s u v (target d))
    (ok : Proof Δ (inForm (Descent.room m d) (cons (.numeral 3) x)))
    (l : Row Δ (wide m) g (goal r s u v (.unary .succ d) x)) :
    Row Δ (wide m) g (goal r s u v d (cons (.numeral 3) x)) := by
  have a := raiseOk (formProof m (.unary .succ d)
    (Descent.widen (addSucc m d).symmEq (Bounds.childBound ok)))
  have p := raiseOk (formProof m d ok)
  have src := sourceEq h.ctx p ((raiseMove (exEq x d)).eqTrans (raiseTag _ _))
  have sub := l.cast (changeDepth r s u v _ _ (AnswerCode.Route.Service.numeralStep d))
  exact binderRow h a (valueOk x _) p (valueOk _ _) src
    (SourceProgram.Checked.exRow (fromEnv h.ctx) (needLive ok)) sub

def andStep (h : Inputs Δ (wide m) g r s u v (target d))
    (ok : Proof Δ (inForm (Descent.room m d) (split (.numeral 2) x y)))
    (l : Row Δ (wide m) g (goal r s u v d x)) (t : Row Δ (wide m) g (goal r s u v d y)) :
    Row Δ (wide m) g (goal r s u v d (split (.numeral 2) x y)) := by
  have k := Bounds.splitAt (Bounds.andArity x y) ok
  have a := raiseOk (formProof m d k.conjLeft)
  have b := raiseOk (formProof m d k.conjRight)
  have p := raiseOk (formProof m d ok)
  have src := sourceEq h.ctx p (dyadic 9 (andEq x y d))
  exact bothRow h a (valueOk x _) b (valueOk y _) p (valueOk _ _) src
    (SourceProgram.Checked.andRow (fromEnv h.ctx) (needLive ok)) l t

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
