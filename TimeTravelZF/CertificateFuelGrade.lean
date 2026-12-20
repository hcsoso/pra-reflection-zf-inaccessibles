import TimeTravelZF.CertificateFuelNumber
import TimeTravelZF.BoundaryTIFundedModel

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Fuel
open Program Stopping Indexed Coding
open Inaccessible.Induction.NumericBridge.Tower (grade)

def levelStep :=
  let u := fetch Target.raw W
  let l := fetch Target.l W
  let r := fetch Target.r W
  Target.choose 0 (Target.c 0) (Target.choose 1 (succ.apply₁ u)
    (Target.choose 2 (ifLt l r r l) u))
def level := scan levelStep
def value (x : Nat) := atKey levelStep x 0

theorem levelNode (i x : Nat) : value (node i x) =
    if i = 0 then 0 else if i = 1 then value x + 1 else if i = 2 then
      max (value (unpair x).1) (value (unpair x).2) else value x := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold value
  rw [evalScan]
  change (Target.choose 0 _ (Target.choose 1 _ (Target.choose 2 _ _))).eval
    (Indexed.env levelStep _ _) = _
  simp only [Target.choice,Target.cEq,Symbol.succEval,eval_ifLt,Target.previous,
    Target.previousL,Target.previousR,unpair_pair]
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> omega

theorem valueEq (A : Signed.Formula) : value A.code = grade A := by
  induction A with
  | atom a => rw [Signed.Formula.code, levelNode]; rfl
  | neg a ih => rw [Signed.Formula.code, levelNode, ih]; rfl
  | conj a b l r => rw [Signed.Formula.code, levelNode, unpair_pair, l, r]; rfl
  | ex a ih => rw [Signed.Formula.code, levelNode, ih]; rfl

theorem levelEq (A : Signed.Formula) : level.eval (two A.code 0) = grade A := valueEq A

end TimeTravelZF.Arithmetic.Certificate.Fuel