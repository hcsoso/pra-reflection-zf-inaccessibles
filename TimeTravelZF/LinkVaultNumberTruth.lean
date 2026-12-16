import TimeTravelZF.LinkVaultNumberRead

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

/-- Matching signatures do not identify the two arithmetic expressions.
This evaluates the sending body in the receiving frame when the free slots agree. -/
def returnEquation (xs l j u v : Term n) (a b q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form (.numEq a b)))) t r))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : (F.numEq a b).instN q ∈ Γ)
    (agree : ∀ i, i+1 < max (Aux.width a) (Aux.width b) →
      Proof Δ (.eq (Library.Eval.frame w i) (Library.Eval.frame v i))) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (.eq (interpret (Library.Eval.frame fr) a) (interpret (Library.Eval.frame fr) b)) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  let fr := Env.extended true v (lhs y)
  let σ := ZF.push q Signed.Term.var
  have eq := hypotheses sender src (subTerm σ a) (subTerm σ b) pos
  have L := reopenTerm w ctx xs l j h u v a q hit
    (fun i hi => agree i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
  have B := reopenTerm w ctx xs l j h u v b q hit
    (fun i hi => agree i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
  have mid := (Library.Eval.frameEq w (subTerm σ a)).eqTrans
    (eq.eqTrans (Library.Eval.frameEq w (subTerm σ b)).symmEq)
  exact (Library.Eval.frameEq fr a).symmEq.eqTrans
    (L.symmEq.eqTrans (mid.eqTrans (B.eqTrans (Library.Eval.frameEq fr b))))

def closedReturn (xs l j u : Term n) (a b q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form (.numEq a b)))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form (.numEq a b)))))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : (F.numEq a b).instN q ∈ Γ) (closed : max (Aux.width a) (Aux.width b) ≤ 1)
    (receiver : Proof Δ (Library.Eval.sound v h)) (dst : Builds Δ (Library.Encode.env H) h) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (Library.Eval.sound fr
      (push (tl (sourceF r)) (val (Library.Encode.env (H.map F.liftN))))) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  let fr := Env.extended true v (lhs y)
  have eq := returnEquation (h := h) xs l j u v a b q hit sender src pos (fun _ hi => False.elim (by omega))
  have facts : Equations Δ [F.numEq a b] (Library.Eval.frame fr) := by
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
