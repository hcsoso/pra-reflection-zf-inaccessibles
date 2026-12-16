import TimeTravelZF.LinkMapChildren
import TimeTravelZF.LinkRenameBinder

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Transport
variable {key other : Term n}
def unpackTag (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (.eq f (tagTerm 10 (tl f))) :=
  (Signature.expose (replaceBound tag.symmEq (.refl _) (withinSelf _))).eqTrans
    (mapTwo .nodeCode tag (.refl _))

def objectSent (j : Term n) (eq : Proof Δ (.eq x (tagTerm 3 (pair (lhs x) (rhs x))))) :
    let Y := sent j x
    Proof Δ (.conj (.eq Y (tagTerm 3 (pair (lhs Y) (rhs Y))))
      (.eq (sent j (rhs x)) (rhs Y))) := by
  have out := (mapTwo sendCode eq (.refl (.unary .succ j))).eqTrans (Multi.sendObj _ _ _)
  have e := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  have L := ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq
  have R := ((mapOne .rightCode e).eqTrans (pairFields.right _ _)).symmEq
  exact .conjIntro (out.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode L R))) R

def witnessFacts (s w h x c : Term n) :=
  Formula.conj (.eq x (tagTerm 3 (pair (lhs x) (rhs x)))) (valid s w (tl h) (rhs x) c)

def openBody (old : Proof Δ (valid s w f x c)) (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (witnessFacts s w f x (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (.conjRight (Cert.read old))))) tag

def descendBody (ih : Proof Δ (below N p s y z j a d u v key other l log k (address c h)))
    (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f)))
    (tag : Proof Δ (.eq (hd h) (.numeral 10))) :
    Proof Δ (witnessFacts (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (child c h (prior a u j c h) (lhs c) (firstTarget h))) := by
  have src := (Proof.conjLeft (weak same)).eqTrans tag
  have F := unpackTag src
  have H := unpackTag tag
  have part := Signature.unbind (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := openBody old src
  have grade := (mapOne gradeCode F).eqTrans (Denials.binderRank 0 _)
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have sentEq := objectSent j (Proof.conjLeft data)
  have carried := earlier ih lt call (Proof.conjRight data) part (replaceBound (.refl _) grade bound)
  have redirect := mapThree .readTable (.refl (address c h)) (.refl (prior a u j c h))
    (mapTwo .pairCode (.refl (lhs c)) (targetBody tag))
  exact .conjIntro (.conjLeft sentEq) (replaceTree (redirect.eqTrans (readChild a u j lt))
    (relabel (.refl _) (Proof.conjRight sentEq) carried))
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
