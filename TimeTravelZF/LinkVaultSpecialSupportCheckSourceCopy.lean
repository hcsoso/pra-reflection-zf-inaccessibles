import TimeTravelZF.LinkVaultSpecialSupportCheckSourceReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
/-- A caller can use a different syntax. Only the source label is identified
by equality. The requesting formula must carry its own compatibility proof. -/
def retarget (hit : Proof Δ (pointsTo log k f t r)) (same : Proof Δ (compatible g f)) :
    Proof Δ (pointsTo log k g t r) :=
  .conjIntro (.conjLeft hit) (.conjIntro (.conjLeft (.conjRight hit))
    (Links.join same (.conjRight (.conjRight hit))))

variable (old : State Δ N p s book log vault shelf labels)
include old

def State.copiedLeft (acc : Mixed.Access Δ N p s log h x t r) (tag : Proof Δ (tagged t 3))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) (same : Proof Δ (compatible g h)) :
    let next := result s a d u v j z
    let note := moved a u t
    let body := Scope.bodyOf (Annotation.frame note)
    Side Δ N next labels g note r (leftHole body) :=
  (old.trip a d u v j z).left (retarget (acc.move call sub).index same) (tagMoved a u tag)

def State.copiedRight (acc : Mixed.Access Δ N p s log h x t r) (tag : Proof Δ (tagged t 4))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) (same : Proof Δ (compatible g h)) :
    let next := result s a d u v j z
    let note := moved a u t
    let body := Scope.bodyOf (Annotation.frame note)
    Side Δ N next labels g note r (rightHole body) :=
  (old.trip a d u v j z).right (retarget (acc.move call sub).index same) (tagMoved a u tag)

def State.copiedCollection (acc : Mixed.Access Δ N p s log h x t r) (tag : Proof Δ (tagged t 5))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) (same : Proof Δ (compatible g h)) :
    let next := result s a d u v j z
    let note := moved a u t
    let body := Scope.bodyOf (Annotation.frame note)
    Answer Δ N next g note r (colHole (fst body) (snd body)) (snd body) .one ×
      Proof Δ (Travel.slot (Scope.argsOf (Annotation.frame note)) (fst body) (chosen (Annotation.frame note))) :=
  (old.trip a d u v j z).collection (retarget (acc.move call sub).index same) (tagMoved a u tag)
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
