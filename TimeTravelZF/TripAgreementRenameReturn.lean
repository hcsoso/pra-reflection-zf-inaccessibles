import TimeTravelZF.TripAgreementRenameApplications

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open Joint (valid maskPush)
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

/-- Open at the saved slot i and substitute the caller's slot b. Only
the caller environment moves on return. -/
def returnAt (ok : Proof Δ (Mixed.ready s r h x m))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s m y))
    (left : Proof Δ (inRange x i)) (right : Proof Δ (inRange y b))
    (hit : Proof Δ (agrees s (Env.get m i) (Env.get y b))) :
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b)
      (boardFor s r) (push (Env.get x i) x) (shift y (width (Annotation.page r)))) := by
  let B := width (Annotation.page r)
  have oldBody := Mixed.openNote ok old left hit
  have moved := Rows.shifted B (.refl _) right
  have newRight := replaceBound (Rows.movedSize B (.refl _)).symmEq (.refl _) right
  have e := mapTwo .nodeCode moved.symmEq (.refl (shift y B))
  have masked := (maskPush (Env.get (shift y B) b) (shift y B) (Δ := Δ)).eqTrans
    (maskPush (plus B (Env.get y b)) (shift y B)).symmEq
  exact instantiateValid newRight (.conjIntro
    (Pass.bindings (.refl _) e (.conjLeft oldBody))
    (Pass.bindings (.refl _) masked (.conjRight oldBody)))

/-- A substituted formula can already be in the archive when another
copy takes place. The substitution index is independent of both shifts. -/
def copiedInstance (a c t p j z : Term n) (ok : Proof Δ (Mixed.ready s r h x m))
    (arg : Proof Δ (inRange y b))
    (live : Proof Δ (valid f g s m (push (Env.get y b) y))) :
    let note := Archive.moved a t r
    let out := boardFor (result s a c t p j z) note
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b)
      out x (shift (shift y (width t)) (width (Annotation.page note)))) :=
  Mixed.afterCopy a c t p j z ok (instantiateValid arg live)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
