import TimeTravelZF.TripAgreementProofTreePathGeometryChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange
namespace GeometryCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}
def relabel (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (law : Proof Δ (rule labels H d i N p s log key t v a x c h m y b out)) :
    Proof Δ (rule labels H d i N p s log key t v f x c h m y g out) := by
  rw [← inst] at law ⊢
  refine Annotation.transport free ?_ law
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (
    consEq (ef.symmEq) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (eg.symmEq) (consEq (.refl _) (fun j => Fin.elim0 j)))))))))))))))))))

variable (F : Frame Δ labels H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
include F old

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : ∀ {Γ : List (Formula n)}, Frame Γ labels H r d i N p s log key t v a x c h m y b →
      Proof Γ (invariantAt N p s log key t h v m y a b x c) →
      Proof Γ (certified labels s t c (Copy.output H d i r))) :
    Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  let A := invariantAt N p s log key t h v m y a b x c
  have ih : Proof Δ (.imp A (certified labels s t c (Copy.output H d i r))) :=
    .impIntro (step ((F.recode ef eg).under A) (.logical (.premise .zero)))
  have law : Proof Δ (rule labels H d i N p s log key t v a x c h m y b (Copy.output H d i r)) :=
    .impIntro (.impIntro (PRA.under _ (PRA.under _ ih)))
  exact .impElim (.impElim (.impElim (relabel ef eg law) F.fits) F.auth) old

def dispatch : Proof Δ (certified labels s t c (Copy.output H d i r)) := by
  have tag := Proof.conjLeft (Links.weak (Proof.conjLeft (comparison old)))
  let A := Formula.eq (hd f) (.numeral 9)
  let B := Formula.eq (hd f) (.numeral 10)
  let C := Formula.eq (hd f) (.numeral 11)
  refine casesOf (P := A) (Q := A.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (A :: Δ) A := assumeEq
    exact specialize (F.under _) (PRA.under _ old) (Cert.exposePair e)
      (Cert.exposePair ((PRA.under _ tag).eqTrans e)) atPair
  have f1 := F.under A.neg
  have o1 := PRA.under A.neg old
  have t1 := PRA.under A.neg tag
  refine casesOf (P := B) (Q := B.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (B :: A.neg :: Δ) B := assumeEq
    exact specialize (f1.under _) (PRA.under _ o1) (Cert.Vault.Dynamic.reveal (j := 9) e)
      (Cert.Vault.Dynamic.reveal (j := 9) ((PRA.under _ t1).eqTrans e)) atObject
  have f2 := f1.under B.neg
  have o2 := PRA.under B.neg o1
  have t2 := PRA.under B.neg t1
  refine casesOf (P := C) (Q := C.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (C :: B.neg :: A.neg :: Δ) C := assumeEq
    exact specialize (f2.under _) (PRA.under _ o2) (Cert.Vault.Dynamic.reveal (j := 10) e)
      (Cert.Vault.Dynamic.reveal (j := 10) ((PRA.under _ t2).eqTrans e)) atNumber
  exact atLeaf (f2.under _) (PRA.under _ o2)
    (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
end GeometryCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
