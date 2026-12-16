import TimeTravelZF.MatchGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


def renameP (s : Program 2) (a fuel env : Program 1) :=
  (paramCourse (Renaming.step s)).apply₂ (pairCode.apply₂ a fuel) env
def lhsP (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  ifZero.apply₃ p.flag (renameP s a p.fuel p.u) (renameP t a p.fuel p.v)
def rhsP (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  ifZero.apply₃ p.flag (renameP t a p.fuel p.v) (renameP s a p.fuel p.u)
def outsideP (d a : Program 1) := ifZero.apply₃ (scopedZF.apply₂ d a) (constNat 1 1) (.zero 1)
def boundsP (p : Params (Program 1)) (a : Program 1) :=
  add.apply₂ (sub.apply₂ a p.fuel)
    (add.apply₂ (sub.apply₂ p.fuel (leftCode.apply₁ p.u)) (sub.apply₂ p.fuel (leftCode.apply₁ p.v)))
def indicesP (s t : Program 2) (p : Params (Program 1)) :=
  let level := sub.apply₂ p.m p.r
  let depth := fun v => sub.apply₂ (leftCode.apply₁ v) p.fuel
  let first := s.apply₂ (.zero 1) (rightCode.apply₁ p.u)
  let second := t.apply₂ (.zero 1) (rightCode.apply₁ p.v)
  add.apply₂ (add.apply₂ (deltaP (depth p.u) level) (deltaP (depth p.v) level))
    (Align.testP p.x p.y first second)
def limitsP (p : Params (Program 1)) (l r : Program 1) :=
  add.apply₂ (add.apply₂ (outsideP p.d l) (outsideP p.d r))
    (add.apply₂ (sub.apply₂ p.r p.m) (sub.apply₂ (pairCode.apply₂ l r) p.r))
def guardP (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  add.apply₂ (add.apply₂ (outsideP p.e a) (boundsP p a))
    (add.apply₂ (indicesP s t p) (limitsP p (lhsP s t p a) (rhsP s t p a)))

variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}
variable {xs : Fin 1 → Term n} {p : Params (Program 1)} {u : Program 1}

def renamed (s t : Program 2) (h : Reads Δ xs p z) (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (lhsP s t p u) xs) (z.lhs s t a)) ×
    Proof Δ (.eq (.app (rhsP s t p u) xs) (z.rhs s t a)) := by
  have key := binaryComp .pairCode _ _ xs e h.fuel
  have f := binaryComp (paramCourse (Renaming.step s)) _ _ xs key h.u
  have g := binaryComp (paramCourse (Renaming.step t)) _ _ xs key h.v
  exact ⟨ternaryComp .ifZero _ _ _ xs h.flag f g,ternaryComp .ifZero _ _ _ xs h.flag g f⟩

def outsideEq {v : Program 1} (d : Proof Δ (.eq (.app v xs) b)) (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (outsideP v u) xs) (outside b a)) :=
  ternaryComp .ifZero _ _ (.zero 1) xs (binaryComp scopedZF _ _ xs d e)
    (oneEq xs) (.equation (.zero xs))

def guardEq (s t : Program 2) (h : Reads Δ xs p z) (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (guardP s t p u) xs) (guard s t z a)) := by
  have l := unaryComp .leftCode _ xs h.u
  have r := unaryComp .leftCode _ xs h.v
  have room := binaryComp .add _ _ xs (binaryComp .sub _ _ xs e h.fuel)
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.fuel l) (binaryComp .sub _ _ xs h.fuel r))
  have d := binaryComp .sub _ _ xs h.m h.r
  have off := binaryComp .add _ _ xs (deltaEq (binaryComp .sub _ _ xs l h.fuel) d)
    (deltaEq (binaryComp .sub _ _ xs r h.fuel) d)
  have zero : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  have hd := Align.testEq h.x h.y (binaryComp s _ _ xs zero (unaryComp .rightCode _ xs h.u))
    (binaryComp t _ _ xs zero (unaryComp .rightCode _ xs h.v))
  have pair := renamed s t h e
  have sc := binaryComp .add _ _ xs (outsideEq h.d pair.1) (outsideEq h.d pair.2)
  have lim := binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.r h.m)
    (binaryComp .sub _ _ xs (binaryComp .pairCode _ _ xs pair.1 pair.2) h.r)
  exact binaryComp .add _ _ xs (binaryComp .add _ _ xs (outsideEq h.e e) room)
    (binaryComp .add _ _ xs (binaryComp .add _ _ xs off hd) (binaryComp .add _ _ xs sc lim))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
