import TimeTravelZF.TripAgreementLaunch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Inputs Inputs.Archive.Links.Cert.Vault.Special

def atArgument (tag : Nat) (lt : tag < 3) (old : Proof Δ (Rows.done s g x y))
    (arg : Proof Δ (inRange g b)) (l : Proof Δ (inRange (push b g) i))
    (r : Proof Δ (inRange (push b g) j)) :
    Proof Δ (pairValues s (push (Env.get x b) x) y i j
      (.binary (Commute.targetRename instantiateIndex) (joinCode tag i j) b)) :=
  instantiatePair tag lt old (Rows.recovered old arg) l r

/-- After a copy and a return the two argument lookups use the same
source index. The caller's object list has undergone both shifts. -/
def copiedInstance (tag : Nat) (lt : tag < 3) (a c t p k z : Term n)
    (h : Proof Δ (Rows.onNote s u g x y)) (arg : Proof Δ (inRange g b))
    (l : Proof Δ (inRange (push b g) i)) (r : Proof Δ (inRange (push b g) j)) :
    let note := Archive.moved a t u
    let out := Mixed.boardFor (result s a c t p k z) note
    let caller := shift (shift y (width t)) (width (Annotation.page note))
    Proof Δ (pairValues out (push (Env.get x b) x) caller i j
      (.binary (Commute.targetRename instantiateIndex) (joinCode tag i j) b)) :=
  atArgument tag lt (Rows.copiedNote a c t p k z h) arg l r
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
