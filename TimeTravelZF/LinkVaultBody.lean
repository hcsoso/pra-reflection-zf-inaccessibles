import TimeTravelZF.LinkRenameInduction
import TimeTravelZF.LinkVaultBranches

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
open ZF.Bisimulation

def liftCompatible (f : Term n) :
    Proof Δ (compatible f (.unary Commute.targetLift f)) := by
  let ys : Fin 1 → Term n := Fin.cases f Fin.elim0
  have e := binaryComp (Δ := Δ) (Commute.targetRename liftIndex) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact Links.join (Signature.rename liftIndex f .zero) (formulaEq e.symmEq)

def instanceCompatible (f b : Term n) :
    Proof Δ (compatible (Inst.result f b) f) := by
  have e := Signature.rename (Δ := Δ) instantiateIndex f b
  exact .conjIntro (Proof.conjLeft e).symmEq (Proof.conjRight e).symmEq

def receiverShape (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r)) :
    Proof Δ (.eq (sourceF r) (tagTerm 10 (tl (sourceF r)))) := by
  have e := (Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))).symmEq.eqTrans (headEq _ _)
  have live : Proof Δ (nonzeroTerm (sourceF r)) := by
    refine .impIntro (.impElim (.succNotZero (.numeral 9)) ?_)
    exact (PRA.under _ e.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode e (.refl _))


def bodyCompatible (b : Term n) (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r)) :
    Proof Δ (compatible (Inst.result f b) (tl (sourceF r))) :=
  Links.join (instanceCompatible _ _) (Signature.unbind
    (Links.join (Proof.conjRight (Proof.conjRight hit)) (formulaEq (receiverShape hit))))

def bodyTree (t r c : Term n) :=
  Transport.tree (keyData t) (Annotation.page t) (origin t) c (tl (sourceF r))

def sendBody (call : Proof Δ (Denials.usable N p s (keyDot t) (markDot t) (origin t)
      (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) (counter t)
      (tagTerm 10 f) (Annotation.left t)))
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r))
    (old : Proof Δ (Cert.valid (world N p s) (scope log) (Inst.result f b) x c)) :
    Proof Δ (Cert.valid (world N p (returnsTo s t)) (scope log) (tl (sourceF r))
      (sent (origin t) x) (bodyTree t r c)) := by
  have grade := (Proof.conjRight (instanceCompatible (Δ := Δ) f b)).eqTrans
    (Denials.binderRank 0 f).symmEq
  exact Transport.carry call old (bodyCompatible b hit)
    (replaceBound (.refl _) grade.symmEq (withinSelf _))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
