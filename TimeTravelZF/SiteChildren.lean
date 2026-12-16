import TimeTravelZF.SiteSegment

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Placement
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def unary (e : Proof Δ (part t pc (Stock.cellTerm .one u ctx l .zero))) :
    Proof Δ (part t pc l) := place (expand e (oneRows _ _ _))

def split (e : Proof Δ (part t pc (Stock.cellTerm (.numeral 2) u ctx l r))) :
    Proof Δ (part t pc l) × Proof Δ (part t (plus pc (size (entries l))) r) :=
  both (expand e (splitRows _ _ _ _))

def skip (pc l : Term n) :
    Proof Δ (.eq (.binary skipLeft pc l) (plus (.unary .succ pc) (size (entries l)))) := by
  let ys : Fin 2 → Term n := Fin.cases pc (Fin.cases l Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) ys) pc) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) l) := .equation (.proj 1 ys)
  exact binaryComp .add _ _ ys
    ((binaryComp .add _ _ ys a (oneEq ys)).eqTrans
      ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))
    (unaryComp Lists.size _ ys (unaryComp tableCode _ ys b))

def move (h : Proof Δ (.eq i j)) (e : Proof Δ (part t j x)) : Proof Δ (part t i x) :=
  place ((mapTwo Lists.drop h (.refl t)).eqTrans e)

structure Children (Δ : List (Formula n)) (t pc l r : Term n) where
  lookup : Proof Δ (Travel.slot t pc l)
  left : Proof Δ (part t (.unary .succ pc) l)
  right : Proof Δ (part t (.binary skipLeft pc l) r)

def cut (e : Proof Δ (part t pc (cutCell f ctx l r))) : Children Δ t pc l r := by
  have head := (expand e (cutRows _ _ _ _)).eqTrans (catCons _ _ _)
  have children := both ((dropNext pc t).eqTrans ((popMap head).eqTrans (popNode _ _)))
  exact ⟨cellSlot head,children.1,move (skip pc l) children.2⟩

end TreeScan.Travel.Placement

end TimeTravelZF.Aux.Replay.Numeric.Internal
