import TimeTravelZF.LinkMapEval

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
def replaceTree (eq : Proof Δ (.eq b c)) (old : Proof Δ (valid s w f x c)) :
    Proof Δ (valid s w f x b) := by
  have hdEq := mapOne .leftCode (mapOne .pred eq.symmEq)
  have tlEq := mapOne .rightCode (mapOne .pred eq.symmEq)
  have info := mapOne .rightCode (mapOne .rightCode hdEq)
  have head := mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x)
    (mapTwo .pairCode (mapOne .leftCode info) (mapOne .rightCode info)))
  have kids := mapTwo .pairCode (mapOne .leftCode tlEq) (mapOne .rightCode tlEq)
  exact .conjIntro (eq.eqTrans ((Proof.conjLeft old).eqTrans (mapTwo .nodeCode head kids)))
    ((mapTwo (paramCourse Cert.step) eq (.refl _)).eqTrans (.conjRight old))

def earlier (ih : Proof Δ (below N p s y z j a d u v key other l log k i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (address c h))))
    (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f))) :
    Proof Δ (valid (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (tree a u j c h)) := by
  have testOk := (Test.correct _ free).take
    ((testEq N p s y z j a d u v key other l log k c h).symmEq.eqTrans (Inputs.read ih lt))
  rw [instantiate] at testOk
  have labels := identify (Proof.conjLeft old)
  have F := Proof.conjLeft labels
  have X := Proof.conjRight labels
  have root := relabel F.symmEq X.symmEq old
  have comp := Links.join (formulaEq F) same
  have grade := replaceBound (.refl _) (mapOne gradeCode F.symmEq) bound
  exact relabel (.refl _) (mapTwo sendCode X (.refl _))
    (.impElim testOk (.conjIntro call (.conjIntro root (.conjIntro comp grade))))

def readChild (a u j : Term n)
    (lt : Proof Δ (Internal.lower (address c h) (.unary .succ (address b f)))) :
    Proof Δ (.eq (child c h (prior a u j c h) b f) (tree a u j b f)) :=
  paramRead step (request a u j) lt

def descent (matchC : Proof Δ (matchesAt f x c))
    (tag : Proof Δ (.eq (hd h) (.numeral 9))) :
    Proof Δ (.conj
      (Internal.lower (address c h) (.unary .succ (address (lhs c) (lhs h))))
      (Internal.lower (address c h) (.unary .succ (address (rhs c) (rhs h))))) := by
  have target := exposePair tag
  exact .conjIntro
    (Compare.smaller (replaceBound matchC.symmEq (.refl _) (leftSmaller _ _ _))
      (replaceBound target.symmEq (.refl _) (leftSmaller _ _ _)))
    (Compare.smaller (replaceBound matchC.symmEq (.refl _) (rightSmaller _ _ _))
      (replaceBound target.symmEq (.refl _) (rightSmaller _ _ _)))
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
