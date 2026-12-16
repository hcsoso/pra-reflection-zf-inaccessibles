import TimeTravelZF.TripAgreementProofTreePathCopyFrame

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
namespace Copy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {key H out : Term n}

def terminalCheck (stop : Proof Δ (Cert.terminalTag f)) (h₀ : Proof Δ (Depth.Atomic.safe s f x))
    (e : Proof Δ (.eq x w)) : Proof Δ (Depth.Inspect.ok s (node (header f w y z) .zero .zero)) := by
  have chk : Proof Δ (Depth.Inspect.check s f x (Depth.Inspect.value s .zero)
      (Depth.Inspect.value s .zero)) :=
    .conjIntro h₀ (.conjIntro
      (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq)))))
  refine Depth.Inspect.make _ _ ?_
  rw [← Depth.Inspect.inst] at chk ⊢
  exact Annotation.transport Depth.Inspect.free
    (consEq (.refl _) (consEq (.refl _) (consEq e
      (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i)))))) chk

def atPair (F : Frame Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (joinCode 9 a b) (joinCode 9 f g) x c)) :
    Proof Δ (certified N p s log t v (joinCode 9 a b) x c (output H d i r)) := by
  have lt := smallerChildren old
  have both := pairInvariant old
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq) (.conjLeft both)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq) (.conjRight both)
  refine F.finish (paired (headEq _ _) _ _)
    (.conjIntro (copiedPair (.conjLeft old) (.conjLeft L) (.conjLeft B)) (.impIntro ?_))
  have kids := Depth.Inspect.split (PRA.under (Depth.Inspect.ok s c)
    (Proof.conjLeft (Proof.conjLeft old))) assumeEq
  exact Depth.Inspect.combine (.impElim (PRA.under _ (.conjRight L)) (.conjLeft kids))
    (.impElim (PRA.under _ (.conjRight B)) (.conjRight kids))

def atObject (F : Frame Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 10 f) (tagTerm 10 g) x c)) :
    Proof Δ (certified N p s log t v (tagTerm 10 f) x c (output H d i r)) := by
  have auth := ticket F.auth
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toObject F.eq) (objectInvariant old auth)
  exact F.finish (obj (headEq _ _) _ _) (.conjIntro (copiedObject (.conjLeft old) auth (.conjLeft B))
    (.impIntro (Depth.Inspect.object (.impElim (PRA.under _ (.conjRight B))
      (Depth.Inspect.unpackObject (PRA.under _ (.conjLeft (.conjLeft old))) assumeEq)))))

def atNumber (F : Frame Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (invariantAt N p s log key t h v m y (tagTerm 11 f) (tagTerm 11 g) x c)) :
    Proof Δ (certified N p s log t v (tagTerm 11 f) x c (output H d i r)) := by
  have B := F.child (.conjLeft (smallerChildren old)) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (numberInvariant old)
  exact F.finish (num (headEq _ _) _ _) (.conjIntro (copiedNumber (.conjLeft old) (.conjLeft B))
    (.impIntro (Depth.Inspect.number (.impElim (PRA.under _ (.conjRight B))
      (Depth.Inspect.unpackNumber (PRA.under _ (.conjLeft (.conjLeft old))) assumeEq)))))

def atLeaf (F : Frame Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (invariantAt N p s log key t h v m y f g x c))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (certified N p s log t v f x c (output H d i r)) :=
  by
    refine F.finish (terminal stop _ _) (.conjIntro
      (copiedLeaf (.conjLeft old) (ticket F.auth) (paid old)
        (.conjLeft (comparison old)) (.conjRight (comparison old)) stop) (.impIntro ?_))
    have src := Depth.Inspect.read (PRA.under (Depth.Inspect.ok s c)
      (Proof.conjLeft (Proof.conjLeft old))) assumeEq
    have same := Proof.conjLeft (Links.weak (Proof.conjLeft (comparison old)))
    have tag := Depth.Atomic.transfer (t := s) (y := x) ⟨.refl _,fun h => h,fun h => h⟩
      (g := f) (PRA.under _ same.symmEq) (Proof.conjLeft src)
    exact terminalCheck (PRA.under _ stop) (Depth.Atomic.send _ _ _ _ _ _ tag)
      (mapTwo sendCode (.refl _) (PRA.under _ (.conjLeft F.auth)))
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
