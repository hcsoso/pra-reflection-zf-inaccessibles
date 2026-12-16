import TimeTravelZF.TripAgreementProofTreeChildren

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

def inactive {i j : Nat} {A : Formula n} (ne : i ≠ j) :
    Proof Δ (.imp (.eq (hd (tagTerm i f)) (.numeral j)) A) :=
  .impIntro (.absurd (.impElim (Anchor.distinct i j ne)
    ((headEq _ _).symmEq.eqTrans assumeEq)))

def positive {i : Nat} (ne : i ≠ 8) :
    Proof Δ (row testAt (baseAt N p s log y (Env.obj y)) (tagTerm i f) x z) :=
  Track.Batch.give (inactive ne)

def leftField (i : Nat) (a b : Term n) :
    Proof Δ (.eq (lhs (tagTerm i (pair a b))) a) :=
  (mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _)

def rightField (i : Nat) (a b : Term n) :
    Proof Δ (.eq (rhs (tagTerm i (pair a b))) b) :=
  (mapOne .rightCode (tailEq _ _)).eqTrans (pairFields.right _ _)

def rebuild (i : Nat) (a b : Term n) :
    let X := tagTerm i (pair a b)
    Proof Δ (.eq X (tagTerm i (pair (lhs X) (rhs X)))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .pairCode (leftField i a b).symmEq (rightField i a b).symmEq)

def combine (z : Term n) (left : Proof Δ (valid N p s log y f x a))
    (right : Proof Δ (valid N p s log y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (valid N p s log y F X (node (header F X y z) a b)) := by
  have L := relabel (.refl _) (leftField 9 f g).symmEq (leftField 2 x w).symmEq left
  have R := relabel (.refl _) (rightField 9 f g).symmEq (rightField 2 x w).symmEq right
  exact make (.conjIntro (positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (agrees s t t))
    (body : Proof Δ (valid N p s log (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (valid N p s log y F X (node (header F X y z) a b)) := by
  have e := (leftField (Δ := Δ) 3 t x).symmEq
  have H := relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (rightField 3 t x).symmEq body
  exact make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))

def packNumber (z b : Term n)
    (body : Proof Δ (valid N p s log (Env.extended true y t) f x a)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (pair t x)
    Proof Δ (valid N p s log y F X (node (header F X y z) a b)) := by
  have e := (leftField (Δ := Δ) 4 t x).symmEq
  have H := relabel (mapTwo (extendFrame true) (.refl y) e) (tailEq (.numeral 11) f).symmEq
    (rightField 4 t x).symmEq body
  exact make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ (.conjIntro (rebuild 4 t x) H))))))
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
