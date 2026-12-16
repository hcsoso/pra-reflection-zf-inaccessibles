import TimeTravelZF.LinkVaultWitness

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
def receiverShape (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r)) :
    Proof Δ (.eq (sourceF r) (tagTerm 10 (tl (sourceF r)))) := by
  have e := (Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))).symmEq.eqTrans (headEq _ _)
  have live : Proof Δ (nonzeroTerm (sourceF r)) := by
    refine .impIntro (.impElim (.succNotZero (.numeral 9)) ?_)
    exact (PRA.under _ e.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode e (.refl _))

/-- The receiving body can differ from the sending body. Shadowing
ensures that older equal formulas cannot intercept this lookup. -/
def reopenInstance (w b ctx xs l j h u v i m : Term n)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 10 f) t r)) :
    let d := tl (sourceF r)
    let y := sent j (instArg w b ctx xs l)
    let z := witnessValue (push (sourceF r) h) (push y u) d
    let frame := Env.extended false v (lhs z)
    Proof Δ (.conj (.eq (.binary objectAt frame .zero) (plus (.unary .succ j) (.binary objectAt w b)))
      (.conj (.eq (rhs z) (sent j (Exit.get ctx xs (Exit.premise l))))
        (.conj (.eq (.binary objectAt frame (.unary .succ i)) (.binary objectAt v i))
          (.eq (.binary numberAt frame m) (.binary numberAt v m))))) := by
  let d := tl (sourceF r)
  let y := sent j (instArg w b ctx xs l)
  let z := witnessValue (push (sourceF r) h) (push y u) d
  have ctxEq := mapTwo .nodeCode (receiverShape hit) (.refl h)
  have sel := (mapTwo findSlot ctxEq (.refl (tagTerm 10 d)))
  have key := (mapTwo Lists.lookup (.refl (push y u)) sel)
  have selectedHead : Proof Δ (selected (push (sourceF r) h) (push y u) (tagTerm 10 d) y) :=
    key.eqTrans (newest h u (tagTerm 10 d) y)
  have head := (getEq selectedHead).eqTrans
    (instanceOutput w b ctx xs l j)
  have payload := (mapOne .rightCode (mapOne .pred head)).eqTrans (tailEq _ _)
  have addr := (mapOne .leftCode payload).eqTrans (pairFields.left _ _)
  have body := (mapOne .rightCode payload).eqTrans (pairFields.right _ _)
  have reads := Env.objectReads (Δ := Δ) v (lhs z) i
  exact .conjIntro ((Proof.conjLeft reads).eqTrans addr)
    (.conjIntro body (.conjIntro (.conjRight reads) (Env.unchangedNumbers _ _ _)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
