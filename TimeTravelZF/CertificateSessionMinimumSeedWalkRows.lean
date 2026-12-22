import TimeTravelZF.CertificateSessionMinimumSeedWalkLaw
import TimeTravelZF.CertificateSessionMinimumSeedDenotationRows
import TimeTravelZF.CertificateRankConnectives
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

def linked (r s u v d a b : Term n) :=
  Pattern.form (direct (args r s u v d a b))
    (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))

structure Inputs (Δ : List (Formula n)) (w g r s u v d : Term n) where
  ctx : Proof Δ (envOk w g)
  left : Proof Δ (expression w r)
  right : Proof Δ (expression w s)
  old : Proof Δ (expression w u)
  new : Proof Δ (expression w v)
  depth : Proof Δ (expression w d)

def Inputs.ok (h : Inputs Δ w g r s u v d) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) : Proof Δ (well w (linked r s u v d a b)) := by
  have l : ∀ i, Proof Δ (expression w (args r s u v d a b i)) :=
    Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth
      (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j)))))))
  exact Pattern.formProof (directValid l).valid
    (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))

def apply3 {j : Nat} {A B C D : Formula j} {τ : Fin j → Term n}
    (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (τ i)))
    (law : Proof [] (.imp A (.imp B (.imp C D))))
    (hA : Row Δ w g (Pattern.form (direct τ) A))
    (hB : Row Δ w g (Pattern.form (direct τ) B))
    (hC : Row Δ w g (Pattern.form (direct τ) C)) :
    Row Δ w g (Pattern.form (direct τ) D) := by
  let V := directValid ok
  let p0 := (Template.Standard.applyFixed V (fromEnv ctx) law).check
  let p1 := applyRow ctx (Pattern.formProof V.valid (.imp B (.imp C D))) p0 hA.check
  let p2 := applyRow ctx (Pattern.formProof V.valid (.imp C D)) p1 hB.check
  let p3 := applyRow ctx (Pattern.formProof V.valid D) p2 hC.check
  exact ⟨_,p3⟩

def apply4 {j : Nat} {A B C E D : Formula j} {τ : Fin j → Term n}
    (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (τ i)))
    (law : Proof [] (.imp A (.imp B (.imp C (.imp E D)))))
    (hA : Row Δ w g (Pattern.form (direct τ) A))
    (hB : Row Δ w g (Pattern.form (direct τ) B))
    (hC : Row Δ w g (Pattern.form (direct τ) C))
    (hE : Row Δ w g (Pattern.form (direct τ) E)) :
    Row Δ w g (Pattern.form (direct τ) D) := by
  let V := directValid ok
  let p0 := (Template.Standard.applyFixed V (fromEnv ctx) law).check
  let p1 := applyRow ctx (Pattern.formProof V.valid (.imp B (.imp C (.imp E D)))) p0 hA.check
  let p2 := applyRow ctx (Pattern.formProof V.valid (.imp C (.imp E D))) p1 hB.check
  let p3 := applyRow ctx (Pattern.formProof V.valid (.imp E D)) p2 hC.check
  let p4 := applyRow ctx (Pattern.formProof V.valid D) p3 hE.check
  exact ⟨_,p4⟩

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
