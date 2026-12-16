import TimeTravelZF.TripAgreementMixedNote

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

def returnNote (ok : Proof Δ (ready s r h x m)) (live : Proof Δ (valid f g s m y)) :
    Proof Δ (valid f g (boardFor s r) x (shift y (width (Annotation.page r)))) :=
  restore _ _ _ (.conjLeft ok) (.conjLeft live)
    (Pass.bindings (Proof.conjRight ok).symmEq (.refl _) (.conjRight live))

def afterCopy (b c t p j z : Term n) (ok : Proof Δ (ready s r h x m))
    (live : Proof Δ (valid f g s m y)) :
    let note := Archive.moved b t r
    let out := boardFor (result s b c t p j z) note
    Proof Δ (valid f g out x (shift (shift y (width t)) (width (Annotation.page note)))) :=
  returnNote (copied b c t p j z ok) (Joint.copy b c t p j z live)

def openNote (ok : Proof Δ (ready s r h x m))
    (live : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s m y))
    (arg : Proof Δ (inRange x i)) (hit : Proof Δ (agrees s (Env.get m i) w)) :
    let B := width (Annotation.page r)
    Proof Δ (valid f g (boardFor s r) (push (Env.get x i) x) (push (plus B w) (shift y B))) :=
  Joint.enter (returnNote ok live) (deliver _ _ _ (meet (.conjLeft ok) arg hit))

def sealed (rows : Proof Δ (exactRows s u a v h p m)) (sizeEq : Proof Δ (.eq (mask m) (mask p)))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s m q))
    (l : Proof Δ (validAt (width u) x)) (mid : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y)) (live : Proof Δ (Travel.slot (history d) x w))
    (down : Proof Δ (mem (pastDown u) (pair x j))) (hit : Proof Δ (same s w y)) (z : Term n) :
    Proof Δ (valid f g (result s a d u v j z) (push x p) (shift (push y q) (width u))) := by
  have scope : Proof Δ (inScope (tagTerm 10 f) (tagTerm 10 g) p q) :=
    Pass.bindings sizeEq.symmEq (.refl _) (.conjRight old)
  have parent := restore d j z rows (.conjLeft old) scope
  have body := Joint.enter parent (memberAgree a v z l mid r live down hit)
  exact .conjIntro (Pass.bindings (.refl _) (shiftCons _ _ _) (.conjLeft body))
    (Pass.bindings (.refl _) (maskShift _ _) (openScope _ _ scope))
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
