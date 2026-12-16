import TimeTravelZF.TripAgreementProofTreePathCopyInduction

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

open Track.Batch (noteAt refAt images)

/-- Only the receiver certificate b and the argument certificate c
are inputs. Their actual formulas and environments are read from
the saved packets and headers. -/
def application (b c : Term n) :=
  let z := pointer b
  let t := noteAt z
  let v := Annotation.frame t
  rebuildAt t v (sourceF (refAt z)) (fst (snd (hd c))) c (Env.obj v)
    (images z) (fst (details c)) (fst (hd c))

def applyCode : Program 2 := Test.term (application (.var 0) (.var 1))

theorem applicationSubst (b c : Term n) :
    (application (.var 0) (.var 1)).subst (binaryArgs b c) = application b c := by
  simp only [application,rebuildAt,run,runAt,pack,addr,radius,limit,plus,sourceF,Env.obj,
    pointer,details,noteAt,refAt,images,Annotation.frame,hd,pair,fst,snd,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  rfl

def applyEq (b : Term n) (ok : Proof Δ (valid N p s log y g x c)) :
    let z := pointer b
    let t := noteAt z
    let v := Annotation.frame t
    Proof Δ (.eq (.binary applyCode b c) (rebuildAt t v (sourceF (refAt z)) x c (Env.obj v)
      (images z) y g)) := by
  have eq := Test.termEq (Δ := Δ) (binaryArgs b c) (application (.var 0) (.var 1))
  rw [applicationSubst] at eq
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  have G := Annotation.head hdr
  have X := Annotation.head (Annotation.tail hdr)
  have Y := Annotation.head (Annotation.tail (Annotation.tail hdr))
  exact eq.eqTrans (mapTwo (paramCourse (foldStep branch assemble)) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (mapTwo .pairCode (.refl _) X)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode Y G))))))

/-- Open a saved denial against a proof of its argument in the
current frame. The rebuilt certificate checks on the restored board
at the saved frame and the exact source formula of the receiver. -/
def applyValid (receiver : Proof Δ (valid N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (valid N p s log y g x c)) :
    let z := pointer b
    let t := noteAt z
    Proof Δ (valid N p (Mixed.boardFor s t) log (Annotation.frame t) (sourceF (refAt z))
      (sent (origin t) x) (.binary applyCode b c)) :=
  changeCert (applyEq b argument) (receive argument (denial receiver))

def applyInspected (receiver : Proof Δ (valid N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (valid N p s log y g x c)) (ok : Proof Δ (Depth.Inspect.ok s c)) :
    Proof Δ (Depth.Inspect.ok (Mixed.boardFor s (noteAt (pointer b))) (.binary applyCode b c)) :=
  .impElim (.conjRight (changeOutput (applyEq b argument)
    (receiveCertified argument (denial receiver)))) ok
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
