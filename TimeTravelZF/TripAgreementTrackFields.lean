import TimeTravelZF.TripAgreementTrackSchema

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

def baseAt (N p s log y q : Term n) := pair N (pair p (pair s (pair log (pair y q))))
def packet (t r m : Term n) := pair t (pair r m)
def noteAt (z : Term n) := fst z
def refAt (z : Term n) := fst (snd z)
def images (z : Term n) := snd (snd z)

def fieldsAt : Arguments 2 14 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let base : Program 2 := .proj 1
  let b1 := R base
  let b2 := R b1
  let b3 := R b2
  let b4 := R b3
  let data : Program 2 := .proj 0
  let form := pred.apply₁ (L data)
  let info := R data
  let pkt := R info
  let rest := R pkt
  let refP := L rest
  let noteP := L pkt
  .cons (L base) (.cons (L b1) (.cons (L b2) (.cons (L b3) (.cons (L b4) (.cons (R b4) (.cons (L form) (.cons (L info) (.cons (L pkt) (.cons (L rest) (.cons (R rest) (.cons (L (R refP)) (.cons (L (R (R (R (R (R (R (R (R (R noteP)))))))))) (.cons (R form) (.nil))))))))))))))

def testAt : Program 2 := .comp (Test.code pattern) fieldsAt

def unpacked (N p s log y q d x z : Term n) :=
  condition N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
    (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def L {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def R {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)

set_option maxHeartbeats 1200000 in
def fieldsEq (N p s log y q d x z : Term n) :
    Proof Δ (.eq (.binary testAt (pair d (pair x z)) (baseAt N p s log y q))
      (.app (Test.code pattern) (terms N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
        (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)))) := by
  let ys := Inputs.args (baseAt N p s log y q) d x z
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair d (pair x z))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (baseAt N p s log y q)) := .equation (.proj 1 ys)
  have b1 := R base
  have b2 := R b1
  have b3 := R b2
  have b4 := R b3
  have form := unaryComp .pred _ ys (L data)
  have info := R data
  have pkt := R info
  have rest := right pkt
  have refP := left rest
  have noteP := left pkt
  refine Proof.replaceArgs (f := Test.code pattern) (xs := argumentTerms ys fieldsAt)
    (ys := terms N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
      (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)) (.equation (.comp _ fieldsAt ys)) ?_
  exact consEq (L base) (consEq (L b1) (consEq (L b2) (consEq (L b3) (consEq (L b4) (consEq (R b4) (consEq (left form) (consEq (L info) (consEq (left pkt) (consEq (left rest) (consEq (right rest) (consEq (left (right refP)) (consEq (left (right (right (right (right (right (right (right (right (right noteP)))))))))) (consEq (right form) (fun i => Fin.elim0 i))))))))))))))

def give (ok : Proof Δ (unpacked N p s log y q d x z)) :
    Proof Δ (row testAt (baseAt N p s log y q) d x z) := by
  unfold unpacked at ok
  rw [← instantiate] at ok
  exact (fieldsEq _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ freePattern).give ok)

def take (ok : Proof Δ (row testAt (baseAt N p s log y q) d x z)) :
    Proof Δ (unpacked N p s log y q d x z) := by
  have h := (Test.correct _ freePattern).take ((fieldsEq _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
  rw [instantiate] at h
  exact h
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
