import TimeTravelZF.TripAgreementRenameReturn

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
open Joint (valid forced)
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

/-- The first field of membership names the object supplied to the
binder. Its two indices need not agree. -/
def request (f g s m y i j b c : Term n) :=
  Formula.conj (valid (tagTerm 10 f) (tagTerm 10 g) s m y)
    (valid (joinCode 1 i j) (joinCode 1 b c) s m y)

def checkedArgument (ok : Proof Δ (Mixed.ready s r h x m))
    (mem : Proof Δ (valid (joinCode 1 i j) (joinCode 1 b c) s m y)) :
    Proof Δ (.conj (inRange x i) (.conj (inRange y b) (agrees s (Env.get m i) (Env.get y b)))) := by
  have atom := pairElim 1 (by decide) (Proof.conjLeft mem)
  have scope := pairElim 1 (by decide) (Proof.conjRight mem)
  have flags := forced (Proof.conjLeft scope)
  have eq := mapTwo getDefault (Proof.conjRight ok).symmEq (.refl i)
  exact .conjIntro (Joint.present (eq.eqTrans (.conjLeft flags)))
    (.conjIntro (Joint.present (.conjRight flags)) (.conjLeft atom))

def answer (ok : Proof Δ (Mixed.ready s r h x m))
    (req : Proof Δ (request f g s m y i j b c)) :
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b)
      (boardFor s r) (push (Env.get x i) x) (shift y (width (Annotation.page r)))) := by
  have arg := checkedArgument ok (Proof.conjRight req)
  exact returnAt ok (.conjLeft req) (.conjLeft arg) (.conjLeft (.conjRight arg))
    (.conjRight (.conjRight arg))

def selectedMember (ok : Proof Δ (Mixed.ready s r h x m))
    (sel : Proof Δ (Rows.selects t m y)) (l : Proof Δ (inRange t b)) (q : Proof Δ (inRange t c)) :
    Proof Δ (valid (joinCode 1 (Env.get t b) (Env.get t c)) (joinCode 1 b c) s m y) := by
  have L := Rows.selected sel l
  have R := Rows.selected sel q
  have left := Grid.inside L
  have right := Grid.inside R
  exact .conjIntro (pairIntro 1 (by decide)
    (Occurrence.transport (.refl _) (Inputs.value L) (Mixed.reflexive ok left))
    (Occurrence.transport (.refl _) (Inputs.value R) (Mixed.reflexive ok right)))
    (Joint.scopedPair 1 (by decide) left right
      (replaceBound (Proof.conjLeft sel).symmEq (.refl _) l)
      (replaceBound (Proof.conjLeft sel).symmEq (.refl _) q))

def fromSelection (ok : Proof Δ (Mixed.ready s r h x m))
    (sel : Proof Δ (Rows.selects t m y)) (l : Proof Δ (inRange t b)) (q : Proof Δ (inRange t c))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s m y)) :
    Proof Δ (request f g s m y (Env.get t b) (Env.get t c) b c) :=
  .conjIntro old (selectedMember ok sel l q)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
