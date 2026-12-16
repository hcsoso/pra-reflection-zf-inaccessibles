import TimeTravelZF.TripAgreementMixedHistory

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
def atIndex (b j z : Term n) (rows : Proof Δ (exactRows s u a v h x m))
    (old : Proof Δ (matchesAt s d m y i l))
    (scope : Proof Δ (matchesAt probe d (mask x) (mask y) i l)) :
    Proof Δ (matchesAt (result s a b u v j z) d x (shift y (width u)) i l) := by
  refine .conjIntro (.conjLeft old) (.impIntro ?_)
  let P := Internal.lower i d
  have H := Proof.impElim (.conjRight (PRA.under P old)) assumeEq
  have S := Proof.impElim (.conjRight (PRA.under P scope)) assumeEq
  have used := forced (.conjRight S)
  have edge := meet (PRA.under P rows) (Joint.present (.conjLeft used)) (.conjRight H)
  exact .conjIntro (.conjLeft H) (Occurrence.transport (.refl _)
    (Rows.shifted _ (.refl _) (Joint.present (.conjRight used))) (deliver b j z edge))

def rule (k s u a v h x m y b j z : Term n) :
    Conditional (world k s m y) (world k probe (mask x) (mask y))
      (world k (result s a b u v j z) x (shift y (width u))) (exactRows s u a v h x m) where
  slot := by
    intro Γ r i l rows old scope
    exact (context _ _ _ _ r).give (atIndex _ _ _ rows ((context k s m y r).take old)
      ((context k probe (mask x) (mask y) r).take scope))

theorem riseRows (s u a v h x m : Term n) :
    (exactRows s u a v h x m).weaken =
      exactRows (rise s) (rise u) (rise a) (rise v) (rise h) (rise x) (rise m) := by
  simp only [exactRows,Rows.pending,Rows.selects,Rows.positions,aligned,Inputs.passes,bad,
    bundle,history,size,pair,snd,Formula.weaken,Formula.rename,rise,Term.rename_binary,
    Term.rename_unary,Term.rename_zero]

def restore (b j z : Term n) (rows : Proof Δ (exactRows s u a v h x m))
    (old : Proof Δ (ObjectWalk.compare f g s m y)) (scope : Proof Δ (inScope f g x y)) :
    Proof Δ (valid f g (result s a b u v j z) x (shift y (width u))) := by
  refine .conjIntro ?_ (Pass.bindings (.refl _) (maskShift _ _) scope)
  refine applyWith (u := world f s m y) (v := world f probe (mask x) (mask y))
    (w := world f (result s a b u v j z) x (shift y (width u))) rows ?_ old scope
  rw [riseRows,riseWorld,riseWorld,riseWorld,riseProbe,riseMask,riseMask,
    Archive.Links.Cert.riseResult,riseOffset]
  exact rule _ _ _ _ _ _ _ _ _ _ _ _
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
