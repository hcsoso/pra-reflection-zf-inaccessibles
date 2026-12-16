import TimeTravelZF.TripAgreementWalkRoot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
def retarget (e : Proof Δ (.eq h g)) (ok : Proof Δ (compare f g s x y)) :
    Proof Δ (compare f h s x y) :=
  (mapTwo (paramCourse step) (mapTwo .pairCode (.refl _) (mapTwo .pairCode e e))
    (.refl _)).eqTrans ok

def instantiatePair (tag : Nat) (lt : tag < 3) (old : Proof Δ (Rows.done s g x y))
    (wit : Proof Δ (agrees s a (Env.get y b)))
    (l : Proof Δ (inRange (push b g) i)) (q : Proof Δ (inRange (push b g) j)) :
    Proof Δ (compare (joinCode tag i j)
      (.binary (Commute.targetRename instantiateIndex) (joinCode tag i j) b) s (push a x) y) := by
  have body := Rows.prepend b old wit
  exact retarget (rootPair instantiateIndex tag lt _ _ _)
    (pairIntro tag lt
      (Occurrence.transport (.refl _) (instantiatedRead _ _ _) (Rows.recovered body l))
      (Occurrence.transport (.refl _) (instantiatedRead _ _ _) (Rows.recovered body q)))

def copied (tag : Nat) (lt : tag < 3) (a c t p k z : Term n)
    (h : Proof Δ (Rows.onNote s u g x y)) (arg : Proof Δ (inRange g b))
    (l : Proof Δ (inRange (push b g) i)) (q : Proof Δ (inRange (push b g) j)) :
    let note := Archive.moved a t u
    let out := Archive.Links.Cert.Vault.Special.Mixed.boardFor (result s a c t p k z) note
    let ys := shift (shift y (width t)) (width (Annotation.page note))
    Proof Δ (compare (joinCode tag i j)
      (.binary (Commute.targetRename instantiateIndex) (joinCode tag i j) b)
      out (push (Env.get x b) x) ys) := by
  have ok := Rows.copiedNote a c t p k z h
  exact instantiatePair tag lt ok (Rows.recovered ok arg) l q
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
