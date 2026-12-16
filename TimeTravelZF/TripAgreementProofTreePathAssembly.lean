import TimeTravelZF.TripAgreementProofTreePathMasks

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

open Cert Cert.Vault.Special Annotation
open Track.Batch (noteAt refAt images packet)

/-- Keep the fields used in the output adjacent. The other fields travel
in the last component and are needed only for descent. -/
def pack (t v f x c h m y g : Term n) :=
  pair (pair t v) (pair (pair f x) (pair c (pair (pair h m) (pair y g))))

def note (q : Term n) := fst (fst q)
def target (q : Term n) := snd (fst q)
def label (q : Term n) := fst (fst (snd q))
def payload (q : Term n) := snd (fst (snd q))
def cert (q : Term n) := fst (snd (snd q))
def extra (q : Term n) := snd (snd (snd q))

def result (q a b : Term n) :=
  outputNode (note q) (target q) (label q) (payload q) (cert q)
    (useLeft (label q) a) (useRight (label q) b)
def assemble : Program 3 := Test.term (result (.var 0) (.var 1) (.var 2))

set_option maxHeartbeats 1800000 in
theorem resultSubst (q a b : Term n) :
    (result (.var 0) (.var 1) (.var 2)).subst (input q a b) = result q a b := by
  simp only [result,outputNode,note,target,label,payload,cert,useLeft,useRight,firstChild,
    secondChild,pick,gap,Commute.delta,node,header,sent,shiftedPacket,pointer,details,
    packet,noteAt,refAt,images,shift,moved,Annotation.encode,keyDot,markDot,origin,keyData,markData,
    Annotation.page,Annotation.pivot,counter,Annotation.left,Annotation.frame,Annotation.deps,
    copy,cap,credit,width,size,plus,hd,fst,snd,pair,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def assembleEq (q a b : Term n) (ok : Proof Δ (children (label q) a b u w)) :
    Proof Δ (.eq (.ternary assemble q a b)
      (outputNode (note q) (target q) (label q) (payload q) (cert q) u w)) := by
  have e := Test.termEq (Δ := Δ) (input q a b) (result (.var 0) (.var 1) (.var 2))
  rw [resultSubst] at e
  exact e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.conjLeft ok) (.conjRight ok)))
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
