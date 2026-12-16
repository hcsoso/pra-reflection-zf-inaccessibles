import TimeTravelZF.LinkVaultNumerical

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
/-- The head lookup takes priority over any duplicate in the saved tail.
The number is unchanged, even when the sender and receiver differ. -/
def reopenNumber (w b ctx xs l j h u : Term n)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r)) :
    let d := tl (sourceF r)
    let y := sent j (numArg w b ctx xs l)
    let z := numberValueAt (push (sourceF r) h) (push y u) d
    Proof Δ (.conj (.eq (lhs z) (.binary numberAt w b))
      (.eq (rhs z) (sent j (Exit.get ctx xs (Exit.premise l))))) := by
  let d := tl (sourceF r)
  let y := sent j (numArg w b ctx xs l)
  let z := numberValueAt (push (sourceF r) h) (push y u) d
  have ctxEq := mapTwo .nodeCode (numberReceiver hit) (.refl h)
  have sel := (mapTwo findSlot ctxEq (.refl (tagTerm 11 d)))
  have key := (mapTwo Lists.lookup (.refl (push y u)) sel)
  have selectedHead : Proof Δ (selected (push (sourceF r) h) (push y u) (tagTerm 11 d) y) :=
    key.eqTrans (newest h u (tagTerm 11 d) y)
  have head := (getEq selectedHead).eqTrans
    (numberOutput w b ctx xs l j)
  have payload := (mapOne .rightCode (mapOne .pred head)).eqTrans (tailEq _ _)
  have addr := (mapOne .leftCode payload).eqTrans (pairFields.left _ _)
  have body := (mapOne .rightCode payload).eqTrans (pairFields.right _ _)
  exact .conjIntro addr body

open Library.Eval Library.Encode Source.Quote

def reopened (w b ctx xs l j h u r : Term n) :=
  numberValueAt (push (sourceF r) h) (push (sent j (numArg w b ctx xs l)) u) (tl (sourceF r))

def numberReads (w b ctx xs l j h u v i : Term n) (k : Nat)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r)) :
    let y := reopened w b ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (.conj (.eq (Library.Eval.frame fr 0) (.binary numberAt w b))
      (.conj (.eq (Library.Eval.frame fr (k+1)) (Library.Eval.frame v k))
        (.eq (.binary objectAt fr i) (.binary objectAt v i)))) :=
  .conjIntro ((readHead _ _).eqTrans (.conjLeft (reopenNumber w b ctx xs l j h u hit)))
    (.conjIntro (readNext _ _ _) (Env.numberReads _ _ _))

def bounded {ρ τ : Nat → Term n} (e : Num)
    (agree : ∀ i, i < Aux.width e → Proof Δ (.eq (ρ i) (τ i))) :
    Proof Δ (.eq (interpret ρ e) (interpret τ e)) := by
  match e with
  | .var i => exact agree i (Nat.lt_succ_self i)
  | .zero => exact .refl _
  | .succ e => exact mapOne .succ (bounded e agree)
  | .add a b =>
    exact mapTwo .add
      (bounded a (fun i lt => agree i (Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _))))
      (bounded b (fun i lt => agree i (Nat.lt_of_lt_of_le lt (Nat.le_max_right _ _))))
  | .mul a b =>
    exact mapTwo .mul
      (bounded a (fun i lt => agree i (Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _))))
      (bounded b (fun i lt => agree i (Nat.lt_of_lt_of_le lt (Nat.le_max_right _ _))))
termination_by structural e

def reopenTerm (w ctx xs l j h u v : Term n) (e q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r))
    (agree : ∀ i, i+1 < Aux.width e → Proof Δ (.eq (Library.Eval.frame w i) (Library.Eval.frame v i))) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    Proof Δ (.eq (.binary numberAt w (val (num (subTerm (ZF.push q Signed.Term.var) e))))
      (.binary numberAt (Env.extended true v (lhs y)) (val (num e)))) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  have key : Proof Δ (.eq (lhs y) (.binary numberAt w (val (num q)))) :=
    .conjLeft (reopenNumber w _ ctx xs l j h u hit)
  refine (machineInstance e q key).eqTrans ((Library.Eval.frameEq _ _).eqTrans
    ((bounded e ?_).eqTrans (Library.Eval.frameEq _ _).symmEq))
  intro i lt
  cases i with
  | zero => exact (readHead _ _).eqTrans (readHead _ _).symmEq
  | succ i => exact (readNext _ _ _).eqTrans ((agree i lt).eqTrans (readNext _ _ _).symmEq)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
