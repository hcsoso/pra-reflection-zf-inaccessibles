import TimeTravelZF.CertificateSessionMinimumSeedFieldAtoms
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement.ObjectWalk (DiagonalRead.accepts)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g w m : Term n}
set_option maxHeartbeats 1100000

open Translation (split)
open Bounds (inTerm inAtom inForm)
open Descent (room)
open TermLink (standardTag binMove)
open SeedDescent.DepthFold (Check Blueprint Contract)

theorem closedFour (σ : Fin 4 → Term n) (j : Nat) :
    Pattern.expr σ (.numeral j) =
      Pattern.expr (fun i => cons .zero (.numeral i.val)) (Term.numeral (n := 0) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change appCode _ _ (cons (Pattern.expr σ (.numeral j)) .zero) =
      appCode _ _ (cons (Pattern.expr _ (Term.numeral (n := 0) j)) .zero)
    rw [ih]


def unaryStep (j : Nat) (h : Data Δ m g r t) (ha : Proof Δ (expression (.unary .succ m) a))
    (law : Proof (n := 3) [] (.imp (safe (.var 0) (.var 1) (.var 2))
      (safe (.var 0) (.var 1) (tagTerm j (.var 2)))))
    (l : Row Δ (.unary .succ m) g (tested r t a)) (e : Proof Δ (.eq x (tag j a))) :
    Row Δ (.unary .succ m) g (tested r t x) := by
  have v := directValid (h.ok ha)
  have f := Template.Standard.applyFixed v (fromEnv h.ctx) law
  have out := Pattern.formProof v.valid (safe (.var 0) (.var 1) (tagTerm j (.var 2)))
  have z : Row Δ (.unary .succ m) g (tested r t (Translation.bin (program .nodeCode)
      (Pattern.expr (direct (args r t a) 0) (.numeral j)) a)) :=
    ⟨_,applyRow h.ctx out f.check l.check⟩
  rw [closedNum] at z
  exact compressed (i := j) (a := a) z e

def binaryStep (j : Nat) (h : Data Δ m g r t)
    (ha : Proof Δ (expression (.unary .succ m) a)) (hb : Proof Δ (expression (.unary .succ m) b))
    (law : Proof (n := 4) [] (.imp (safe (.var 0) (.var 1) (.var 2))
      (.imp (safe (.var 0) (.var 1) (.var 3)) (safe (.var 0) (.var 1) (joinCode j (.var 2) (.var 3))))))
    (l : Row Δ (.unary .succ m) g (tested r t a)) (p : Row Δ (.unary .succ m) g (tested r t b))
    (e : Proof Δ (.eq x (tag j (pair a b)))) : Row Δ (.unary .succ m) g (tested r t x) := by
  let τ := SeedDescent.DepthFold.four r t a b
  have ok : ∀ i, Proof Δ (expression (.unary .succ m) (τ i)) :=
    Fin.cases h.root (Fin.cases h.arg (Fin.cases ha (Fin.cases hb (fun i => Fin.elim0 i))))
  have z : Row Δ (.unary .succ m) g (tested r t (Translation.bin (program .nodeCode)
      (Pattern.expr (direct τ 0) (.numeral j)) (pair a b))) :=
    FormLink.apply2 (τ := τ) h.ctx ok law l p
  rw [closedFour] at z
  exact compressed (i := j) (a := pair a b) z e

def sameStep (h : Data Δ m g r t)
    (a : Proof Δ (inTerm (room m d) x)) (b : Proof Δ (inTerm (room m d) y)) :
    Row Δ (.unary .succ m) g (goal r t d (cons .zero (split (.numeral 0) x y))) := by
  exact atomStep 6 (by decide) (by decide) h (pairOk (termProof m d a) (termProof m d b)) ((atomEq _ d).eqTrans (sameEq (Δ := Δ) x y d))

def lessStep (h : Data Δ m g r t)
    (a : Proof Δ (inTerm (room m d) x)) (b : Proof Δ (inTerm (room m d) y)) :
    Row Δ (.unary .succ m) g (goal r t d (cons .zero (split (.numeral 1) x y))) := by
  exact atomStep 7 (by decide) (by decide) h (pairOk (termProof m d a) (termProof m d b)) ((atomEq _ d).eqTrans (smallerEq (Δ := Δ) x y d))

def negStep (h : Data Δ m g r t) (a : Proof Δ (inForm (room m d) x))
    (l : Row Δ (.unary .succ m) g (goal r t d x)) :
    Row Δ (.unary .succ m) g (goal r t d (cons (.numeral 1) x)) := by
  exact unaryStep 8 h (formProof m _ a) negLaw l (negEq (Δ := Δ) x d)

def exStep (h : Data Δ m g r t) (a : Proof Δ (inForm (room m (.unary .succ d)) x))
    (l : Row Δ (.unary .succ m) g (goal r t (.unary .succ d) x)) :
    Row Δ (.unary .succ m) g (goal r t d (cons (.numeral 3) x)) := by
  exact unaryStep 11 h (formProof m _ a) exLaw l (exEq (Δ := Δ) x d)

def andStep (h : Data Δ m g r t) (a : Proof Δ (inForm (room m d) x))
    (b : Proof Δ (inForm (room m d) y))
    (l : Row Δ (.unary .succ m) g (goal r t d x)) (p : Row Δ (.unary .succ m) g (goal r t d y)) :
    Row Δ (.unary .succ m) g (goal r t d (split (.numeral 2) x y)) := by
  exact binaryStep 9 h (formProof m d a) (formProof m d b) bothLaw l p (andEq (Δ := Δ) x y d)

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
