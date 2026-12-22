import TimeTravelZF.CertificateSessionMinimumSeedFieldRead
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


open Uniform (hypotheses)
open Uniform.Fields.SeedInput (actualCode)

def diagonal (z : Proof Δ (.eq a b)) (t : Term n) :
    Proof Δ (.eq (tested a t a) (tested b t b)) := by
  have e : ∀ i, Proof Δ (.eq (args a t a i) (args b t b i)) :=
    Fin.cases z (Fin.cases (.refl _) (Fin.cases z (fun j => Fin.elim0 j)))
  exact FormLink.moveQF (A := safe (.var 0) (.var 1) (.var 2)) (.imp (.eq _ _) (.eq _ _)) e

def finishRow (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (ht : Proof Δ (expression w t)) (z : Row Δ w g (tested a t a)) :
    Row Δ w g (Pattern.form (direct (slots a t)) (DiagonalRead.accepts (.var 1) (.var 0))) := by
  have law : Proof (n := 2) [] (.imp (safe (.var 0) (.var 1) (.var 0))
      (DiagonalRead.accepts (.var 1) (.var 0))) :=
    .impIntro (conclude (.logical (.premise .zero)))
  have ok : ∀ i, Proof Δ (expression w (slots a t i)) :=
    Fin.cases ha (Fin.cases ht (fun j => Fin.elim0 j))
  have v := directValid ok
  have f := Template.Standard.applyFixed v (fromEnv ctx) law
  have out := Pattern.formProof v.valid (DiagonalRead.accepts (.var 1) (.var 0))
  exact ⟨_,applyRow ctx out f.check z.check⟩

def actualRow {g t : Term 2}
    (ctx : Proof hypotheses (envOk (.unary .succ (.var 0)) g))
    (ht : Proof hypotheses (expression (.unary .succ (.var 0)) t)) :
    Row hypotheses (.unary .succ (.var 0)) g
      (Pattern.form (direct (slots actualCode t)) (DiagonalRead.accepts (.var 1) (.var 0))) := by
  have ok : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  have a := actualProof ok
  have h := rootRow ok ⟨ctx,a,ht⟩
  exact finishRow ctx (moveExpr actualCodeEq a) ht (Row.cast h (diagonal actualCodeEq.symmEq t))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
