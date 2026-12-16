import TimeTravelZF.TripAgreementRenameRequest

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
open Joint (valid)
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

def drawValid (N a k : Term n) (old : Proof Δ (valid f g s m y)) :
    Proof Δ (valid f g (output N s a k) m y) :=
  .conjIntro (Joint.draw N a k (.conjLeft old)) (.conjRight old)

def drawRequest (N a k : Term n) (req : Proof Δ (request f g s m y i j b c)) :
    Proof Δ (request f g (output N s a k) m y i j b c) :=
  .conjIntro (drawValid N a k (.conjLeft req)) (drawValid N a k (.conjRight req))

def copyRequest (a d u v p z : Term n) (req : Proof Δ (request f g s m y i j b c)) :
    Proof Δ (request f g (result s a d u v p z) (shift m (width u)) (shift y (width u)) i j b c) :=
  .conjIntro (Joint.copy a d u v p z (.conjLeft req)) (Joint.copy a d u v p z (.conjRight req))

def answerCopied (a d u v p z : Term n) (ok : Proof Δ (Mixed.ready s r h x m))
    (req : Proof Δ (request f g s m y i j b c)) :
    let note := Archive.moved a u r
    let out := boardFor (result s a d u v p z) note
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b)
      out (push (Env.get x i) x) (shift (shift y (width u)) (width (Annotation.page note)))) :=
  answer (Mixed.copied a d u v p z ok) (copyRequest a d u v p z req)

def answerSelected (a d u v p z : Term n) (ok : Proof Δ (Mixed.ready s r h x m))
    (sel : Proof Δ (Rows.selects t m y)) (l : Proof Δ (inRange t b)) (q : Proof Δ (inRange t c))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s m y)) :
    let note := Archive.moved a u r
    let out := boardFor (result s a d u v p z) note
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g b)
      out (push (Env.get x (Env.get t b)) x) (shift (shift y (width u)) (width (Annotation.page note)))) :=
  answerCopied a d u v p z ok (fromSelection ok sel l q old)
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
