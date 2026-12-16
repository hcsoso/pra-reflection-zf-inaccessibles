import TimeTravelZF.TripAgreementLists

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs Inputs.Archive Inputs.Archive.Links.Cert.Vault.Special

def onNote (s t g x y : Term n) :=
  pending s (Annotation.page t) (Annotation.keyData t) (Annotation.pivot t) g x y

def retag (eu : Proof Δ (.eq u b)) (ea : Proof Δ (.eq a c)) (ev : Proof Δ (.eq v d))
    (ok : Proof Δ (pending s u a v g x y)) : Proof Δ (pending s b c d g x y) := by
  have eq := mapTwo .pairCode (.refl s) (mapTwo .pairCode eu (mapTwo .pairCode ea ev))
  have same := mapTwo (Inputs.check (Inputs.inspect (test true))) (.refl (size g))
    (mapTwo .pairCode eq.symmEq (.refl (pair g (pair x y))))
  exact .conjIntro (.conjLeft ok) (.conjIntro (.conjLeft (.conjRight ok))
    (same.eqTrans (.conjRight (.conjRight ok))))

def onEncoded (m z j d k l w h : Term n) (ok : Proof Δ (pending s u a v g x y)) :
    Proof Δ (onNote s (Annotation.encode m z j a d u v k l w h) g x y) := by
  have e0 := Proof.refl (Δ := Δ) (Annotation.encode m z j a d u v k l w h)
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  exact retag (Annotation.head e5).symmEq (Annotation.head e3).symmEq
    (Annotation.head e6).symmEq ok

def moveNote (b c t p j z : Term n) (h : Proof Δ (onNote s r g x y)) :
    Proof Δ (onNote (result s b c t p j z) (Archive.moved b t r) g x (shift y (width t))) :=
  onEncoded _ _ _ _ _ _ _ _ (carry b c t p j z h)

def returnNote (h : Proof Δ (onNote s t g x y)) :
    Proof Δ (done (Mixed.boardFor s t) g x (shift y (width (Annotation.page t)))) :=
  deliver _ _ _ h

def saveNote (N t w : Term n) (early : Proof Δ (Env.live (count s) g)) :
    Proof Δ (onNote (post N s t .zero) (Mixed.note N s t w) g g g) :=
  onEncoded _ _ _ _ _ _ _ _ (save N t early)

def drawNote (N t k : Term n) (h : Proof Δ (onNote s r g x y)) :
    Proof Δ (onNote (output N s t k) r g x y) :=
  draw N t k h

def copiedNote (b c t p j z : Term n) (h : Proof Δ (onNote s r g x y)) :
    let next := result s b c t p j z
    let note := Archive.moved b t r
    Proof Δ (done (Mixed.boardFor next note) g x
      (shift (shift y (width t)) (width (Annotation.page note)))) :=
  returnNote (moveNote b c t p j z h)
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
