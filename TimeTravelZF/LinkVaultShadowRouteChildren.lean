import TimeTravelZF.LinkVaultShadowRouteStep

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
namespace Route
variable {send : Bool}
def conjunction (ih : Proof Δ (below send s w a u j (index c h z)))
    (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) (tag : Proof Δ (.eq (hd q) (.numeral 9))) :
    Proof Δ (.conj (valid (lhs q) (left send a u j c h) (lhs z))
      (valid (rhs q) (right send a u j c h) (rhs z))) := by
  have info := read (Proof.conjLeft old) ok
  have src := (Proof.conjLeft info).eqTrans tag
  have dst := (Proof.conjLeft (weak same)).symmEq.eqTrans src
  have limits := Transport.descent (Proof.conjLeft old) dst
  have F := exposePair src
  have H := exposePair dst
  have halves := ordered (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := Proof.conjRight (childrenAt (Cert.relabel F (.refl _) old))
  have kids := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))) tag
  have bound := Compare.smaller (Proof.conjRight limits)
    (replaceBound (Proof.conjLeft ok).symmEq (.refl _) (rightSmaller _ _ _))
  exact .conjIntro
    (leftAt ih (.conjLeft ok) (.conjLeft limits) (Transport.targetPair dst)
      (.conjLeft data) (.conjLeft halves) (.conjLeft kids))
    (replace (readChild send a u j (.conjRight limits))
      (earlier ih bound (.conjRight data) (.conjRight halves) (.conjRight kids)))

def object (ih : Proof Δ (below send s w a u j (index c h z)))
    (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) (tag : Proof Δ (.eq (hd q) (.numeral 10))) :
    Proof Δ (valid (tl q) (left send a u j c h) (lhs z)) := by
  have info := read (Proof.conjLeft old) ok
  have src := (Proof.conjLeft info).eqTrans tag
  have dst := (Proof.conjLeft (weak same)).symmEq.eqTrans src
  have F := Transport.unpackTag src
  have H := Transport.unpackTag dst
  have part := Signature.unbind (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := Transport.openBody old src
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have last := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  exact leftAt ih (.conjLeft ok) lt (Transport.targetBody dst) (.conjRight data) part
    (.impElim (.conjLeft last) tag)

def payload (send : Bool) (j x : Term n) := if send then sent j x else x
def witness (send : Bool) (j : Term n) (eq : Proof Δ (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))) :
    Proof Δ (.eq (lhs x) (lhs (payload send j x))) := by
  cases send
  · exact .refl _
  · have out := (mapTwo sendCode eq (.refl (.unary .succ j))).eqTrans (Transport.sendNum _ _ _)
    have data := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
    exact ((mapOne .leftCode data).eqTrans (pairFields.left _ _)).symmEq

def number (ih : Proof Δ (below send s w a u j (index c h z)))
    (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) (tag : Proof Δ (.eq (hd q) (.numeral 11))) :
    Proof Δ (valid (Library.Partial.Walk.opened (tl q) (lhs (payload send j x)))
      (left send a u j c h) (lhs z)) := by
  have info := read (Proof.conjLeft old) ok
  have src := (Proof.conjLeft info).eqTrans tag
  have dst := (Proof.conjLeft (weak same)).symmEq.eqTrans src
  have F := Transport.numberTag src
  have H := Transport.numberTag dst
  have part := Signature.unbindNumber (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := Transport.openNumber old src
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have last := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  have out := leftAt ih (.conjLeft ok) lt (Transport.targetNumber dst) (.conjRight data) part
    (.impElim (.conjRight last) tag)
  exact change (mapTwo (Library.Partial.Walk.run false) (.refl _) (witness send j (.conjLeft data))) out
end Route
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
