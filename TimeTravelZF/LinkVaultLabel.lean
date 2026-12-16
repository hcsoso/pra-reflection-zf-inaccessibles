import TimeTravelZF.LinkVaultProjection
import TimeTravelZF.BookLabel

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
open Library.Eval Library.Encode Source.Quote
variable {Γ H : Ctx}


def bodyEq (j : Nat) {a b : Term n} (h : Proof Δ (.eq (tagTerm j a) (tagTerm j b))) :
    Proof Δ (.eq a b) :=
  (tailEq (.numeral j) a).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred h)).eqTrans (tailEq _ _))

def labelledReturn (xs l j u : Term n) (a b a₂ b₂ q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form (.numEq a b)))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form (.numEq a₂ b₂)))))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : (F.numEq a b).instN q ∈ Γ)
    (link : Proof Δ (.eq (Library.Partial.label w 0 (.exN (.numEq a b)))
      (Library.Partial.label v 0 (.exN (.numEq a₂ b₂)))))
    (receiver : Proof Δ (Library.Eval.sound v h)) (dst : Builds Δ (Library.Encode.env H) h) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (Library.Eval.sound fr
      (push (tl (sourceF r)) (val (Library.Encode.env (H.map F.liftN))))) := by
  have fields := bodyEq 6 (bodyEq 11 link)
  have left := (pairFields.left _ _).symmEq.eqTrans
    ((mapOne .leftCode fields).eqTrans (pairFields.left _ _))
  have right := (pairFields.right _ _).symmEq.eqTrans
    ((mapOne .rightCode fields).eqTrans (pairFields.right _ _))
  exact projectedReturn xs l j u a b a₂ b₂ q hit body sender src pos left right receiver dst
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
