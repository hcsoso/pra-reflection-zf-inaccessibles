import TimeTravelZF.LinkVaultNumberTruth
import TimeTravelZF.BookProjection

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

/-- The two equations may use different syntax and different free slots.
Only the protected projections of the corresponding terms must agree. -/
def projectedReturn (xs l j u : Term n) (a b a₂ b₂ q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form (.numEq a b)))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form (.numEq a₂ b₂)))))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : (F.numEq a b).instN q ∈ Γ)
    (left : Proof Δ (.eq (Library.Partial.project 1 w (val (num a))) (Library.Partial.project 1 v (val (num a₂)))))
    (right : Proof Δ (.eq (Library.Partial.project 1 w (val (num b))) (Library.Partial.project 1 v (val (num b₂)))))
    (receiver : Proof Δ (Library.Eval.sound v h)) (dst : Builds Δ (Library.Encode.env H) h) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (Library.Eval.sound fr
      (push (tl (sourceF r)) (val (Library.Encode.env (H.map F.liftN))))) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  let fr := Env.extended true v (lhs y)
  have key : Proof Δ (.eq (lhs y) (.binary numberAt w (val (num q)))) :=
    .conjLeft (reopenNumber w _ ctx xs l j h u hit)
  let σ := ZF.push q Signed.Term.var
  have mid := hypotheses sender src (subTerm σ a) (subTerm σ b) pos
  have reads := (Library.Eval.frameEq w (subTerm σ a)).eqTrans
    (mid.eqTrans (Library.Eval.frameEq w (subTerm σ b)).symmEq)
  have out := (Library.Partial.instanceValue q left key).symmEq.eqTrans
    (reads.eqTrans (Library.Partial.instanceValue q right key))
  have eq := (Library.Eval.frameEq fr a₂).symmEq.eqTrans
    (out.eqTrans (Library.Eval.frameEq fr b₂))
  have facts : Equations Δ [F.numEq a₂ b₂] (Library.Eval.frame fr) := by
    intro c d mem
    have same := List.mem_singleton.mp mem
    cases same
    exact eq
  exact addEntry (NumericRows.numberTail receiver dst (lhs y))
    (NumericRows.transfer body (NumericRows.entry _ facts (List.mem_cons_self ..)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
