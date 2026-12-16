import TimeTravelZF.TripAgreementJointEdges

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
def context (k s x y r : Term n) : Context Δ (world k s x y) r s (.binary .sub k r) x y := by
  have h := start (Δ := Δ) s k x y
  exact ⟨h.state,mapTwo .sub (pairFields.left _ _) (.refl _),h.left,h.right⟩

structure Extension (s t : Term n) where
  edge : ∀ {Γ : List (Formula n)} {i j : Term n}, Proof Γ (agrees s i j) → Proof Γ (agrees t i j)

def Extension.atIndex (E : Extension s t) (old : Proof Δ (matchesAt s d x y i j)) :
    Proof Δ (matchesAt t d x y i j) := by
  have h := Proof.impElim (.conjRight (PRA.under (Internal.lower i d) old)) assumeEq
  exact .conjIntro (.conjLeft old) (.impIntro (.conjIntro (.conjLeft h) (E.edge (.conjRight h))))

def Extension.rule (E : Extension s t) (k x y : Term n) :
    Rule (world k s x y) (world k s x y) (world k t x y) where
  slot := by
    intro Γ r i j h _
    exact (context k t x y r).give (E.atIndex ((context k s x y r).take h))

def shiftRule (k s x y a b u v j z : Term n) :
    Rule (world k s x y) (world k probe (mask x) (mask y))
      (world k (result s a b u v j z) (shift x (width u)) (shift y (width u))) where
  slot := by
    intro Γ r i l h H
    exact (context _ _ _ _ r).give (carryAt a b u v j z
      ((context k s x y r).take h) ((context k probe (mask x) (mask y) r).take H))

theorem riseWorld (k s x y : Term n) :
    rise (world k s x y) = world (rise k) (rise s) (rise x) (rise y) := by
  simp only [world,pair,rise,Term.rename_binary]

theorem riseProbe : rise (probe (n := n)) = probe := by
  simp only [probe,dots2,edges,push,pair,rise,Term.rename_binary,Term.rename_one,Term.rename_zero]

theorem riseMask (x : Term n) : rise (mask x) = mask (rise x) := by
  simp only [mask,mapped,rise,Term.rename_binary,Term.rename_one]

theorem riseOffset (x u : Term n) : rise (shift x (width u)) = shift (rise x) (width (rise u)) := by
  simp only [shift,width,size,fst,rise,Term.rename_binary,Term.rename_unary]
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
