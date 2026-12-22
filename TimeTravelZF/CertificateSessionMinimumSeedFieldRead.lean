import TimeTravelZF.CertificateSessionMinimumSeedFieldCases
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

open TreeScan.Travel (fst snd)
variable {p : Term n}



def schema : Formula 7 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
theorem plain : QuantifierFree schema :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)

theorem readSchema (m g r t d x p : Term n) :
    schema.subst (FormLink.args m g r t d x p) = claim m g r t d x p := by
  unfold schema
  rw [subClaim]
  rfl

def packed (g r t : Term n) := TreeScan.Travel.pair g (TreeScan.Travel.pair r t)
def emit (m g r t x : Term n) :=
  blueprint.rules.form (TreeScan.Travel.pair m (packed g r t)) .zero x

def readResult (ok : Proof Δ (Uniform.admissible m x)) (g r t : Term n) :
    Proof Δ (claim m g r t .zero x (emit m g r t x)) := by
  let l := packed g r t
  let u := TreeScan.Travel.pair m l
  let p := emit m g r t x
  have h : Proof Δ ((test false).accepts u .zero x p) := casesProof.produce l ok
  rw [atTest] at h
  have a : Proof Δ (claim (fst u) (ctx u) (root u) (arg u) .zero x p) := h
  rw [← readSchema] at a ⊢
  have b : Proof Δ (.eq (snd u) l) := pairFields.right _ _
  have c := (mapOne .rightCode b).eqTrans (pairFields.right g (TreeScan.Travel.pair r t))
  have eqs : ∀ i, Proof Δ (.eq (FormLink.args (fst u) (ctx u) (root u) (arg u) .zero x p i)
      (FormLink.args m g r t .zero x p i)) :=
    Fin.cases (pairFields.left _ _) (Fin.cases ((mapOne .leftCode b).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .leftCode c).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .rightCode c).eqTrans (pairFields.right _ _))
      (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i)))))))
  exact TreeScan.Travel.Inputs.Annotation.transport plain eqs a

def rootRow (ok : Proof Δ (Uniform.admissible m x)) (h : Data Δ m g r t) :
    Row Δ (.unary .succ m) g (goal r t .zero x) :=
  ⟨_,(readResult ok g r t).impElim (.conjIntro h.ctx (.conjIntro h.root h.arg))⟩

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
