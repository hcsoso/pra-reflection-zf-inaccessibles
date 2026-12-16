import TimeTravelZF.TripAgreementProofTreeContextMirror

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

open Inputs (pick)
open Exit (neg)
open Track.Batch (allRows packet)
open Annotation (keyData markData keyDot markDot counter)
variable {ann refs ms : Term n}

def movedCode : Program 3 := Test.term (moved (.var 0) (.var 1) (.var 2))
def movedEq (a u t : Term n) :
    Proof Δ (.eq (.ternary movedCode a u t) (moved a u t)) := by
  have eq := Test.termEq (Δ := Δ) (input a u t) (moved (.var 0) (.var 1) (.var 2))
  refine eq.eqTrans ?_
  simp only [moved,Annotation.encode,keyDot,markDot,origin,keyData,markData,Annotation.page,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Annotation.deps,copy,cap,
    credit,width,size,plus,fst,snd,pair,Term.subst_binary,Term.subst_unary,Term.subst]
  exact .refl _

def moveNote (a u : Term n) (e : Proof Δ (.eq t b)) :
    Proof Δ (.eq (moved a u t) (moved a u b)) :=
  (movedEq a u t).symmEq.eqTrans ((mapThree movedCode (.refl _) (.refl _) e).eqTrans (movedEq _ _ _))

def response (ctx ann refs ms f : Term n) :=
  let t := pick ctx ann (neg f)
  packet (moved (keyData t) (Annotation.page t) (pick ctx ann f)) (pick ctx refs f)
    (shift (images (pick ctx ms f)) (width (Annotation.page t)))

def matchingAnswer (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (link : Proof Δ (linked ctx cs ms)) (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (.eq (pointer (answer ctx cs f)) (response ctx ann refs ms f)) := by
  have note := Proof.conjLeft (sameSelection old link denied)
  exact (appliedPacket _ _).eqTrans ((shiftCongr note (packetAt link hit)).eqTrans
    (mapTwo .pairCode (moveNote _ _ (noteEq old hit)) (mapTwo .pairCode (refEq old hit) (.refl _))))

/-- The old tail must be taken from the slot named by the selected
receiver. The new head is the actual certificate of the sent argument. -/
def linkedReturn (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (link : Proof Δ (linked ctx cs ms)) (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f))
    (tail : Proof Δ (linked (Links.context (pick ctx refs (neg f))) a b)) :
    let r := pick ctx refs (neg f)
    Proof Δ (linked (push (sourceF r) (Links.context r))
      (push (answer ctx cs f) a) (push (response ctx ann refs ms f) b)) :=
  linkedAdd tail (matchingAnswer old link denied hit) _
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
