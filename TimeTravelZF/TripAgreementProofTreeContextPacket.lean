import TimeTravelZF.TripAgreementProofTreeContextClash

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
namespace Context
open Cert (sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt images)
open Annotation (origin)
variable {ctx xs cs : Term n}

open Track.Batch (packet)
open Annotation (keyData markData keyDot markDot counter)
open Path.Copy (applyCode)

def pointerEq (e : Proof Δ (.eq b c)) : Proof Δ (.eq (pointer b) (pointer c)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred e))))

def shiftCode : Program 2 := Test.term (shiftedPacket (.var 0) (.var 1))

def shiftEq (t z : Term n) :
    Proof Δ (.eq (.binary shiftCode t z) (shiftedPacket t z)) := by
  have eq := Test.termEq (Δ := Δ) (Path.binaryArgs t z) (shiftedPacket (.var 0) (.var 1))
  refine eq.eqTrans ?_
  simp only [shiftedPacket,packet,noteAt,refAt,images,shift,moved,Annotation.encode,keyDot,markDot,
    origin,keyData,markData,Annotation.page,Annotation.pivot,counter,Annotation.left,Annotation.frame,
    Annotation.deps,copy,cap,credit,width,size,plus,fst,snd,pair,Term.subst_binary,Term.subst_unary,Term.subst]
  exact .refl _

def shiftCongr (e : Proof Δ (.eq t v)) (h : Proof Δ (.eq z w)) :
    Proof Δ (.eq (shiftedPacket t z) (shiftedPacket v w)) :=
  (shiftEq t z).symmEq.eqTrans ((mapTwo shiftCode e h).eqTrans (shiftEq v w))

def rootPacket (c r : Term n) :
    Proof Δ (.eq (pointer (Path.run Path.branch Path.assemble c r))
      (shiftedPacket (Path.note r) (pointer (Path.cert r)))) := by
  have step := Path.runEq (Δ := Δ) Path.branch Path.assemble .zero c c r
  have eq := step.eqTrans (mapThree Path.assemble (Path.atRoot _ _) (.refl _) (.refl _))
  have head := eq.eqTrans (Path.assembleEq r _ _ (.conjIntro (.refl _) (.refl _)))
  exact (pointerEq head).eqTrans (packetEq _ _ _ _ _ _)

/-- The copied certificate names exactly the shifted packet produced
by the physical return. Validity alone would not give this equality. -/
def appliedPacket (b c : Term n) :
    Proof Δ (.eq (pointer (.binary applyCode b c))
      (shiftedPacket (noteAt (pointer b)) (pointer c))) := by
  have e := Test.termEq (Δ := Δ) (Path.binaryArgs b c) (Path.Copy.application (.var 0) (.var 1))
  rw [Path.Copy.applicationSubst] at e
  let z := pointer b
  let t := noteAt z
  let v := Annotation.frame t
  let r := Path.pack t v (sourceF (refAt z)) (fst (snd (hd c))) c (Env.obj v)
    (images z) (fst (details c)) (fst (hd c))
  have q := Proof.refl (Δ := Δ) r
  exact (pointerEq e).eqTrans ((rootPacket c r).eqTrans
    (shiftCongr (Annotation.head (Annotation.head q))
      (pointerEq (Annotation.head (Annotation.tail (Annotation.tail q))))))
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
