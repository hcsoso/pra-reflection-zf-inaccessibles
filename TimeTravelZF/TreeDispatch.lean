import TimeTravelZF.TreeCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan

/-- A path into the alternatives of a single scan. No premise is
rescanned using a smaller set of rules. -/
inductive Includes (p : Program 3) : Program 3 → Type where
  | here : Includes p p
  | first {a b} : Includes p a → Includes p (eitherP a b)
  | second {a b} : Includes p b → Includes p (eitherP a b)

def Includes.apply {p q : Program 3} (path : Includes p q) {x l r : Term n}
    (yes : Proof Δ (.eq (.ternary p x l r) .one)) :
    Proof Δ (.eq (.ternary q x l r) .one) := by
  match path with
  | .here => exact yes
  | .first sub => exact (branchEq _ _ _ _ _).eqTrans (firstChoice _ (Includes.apply sub yes))
  | .second sub => exact (branchEq _ _ _ _ _).eqTrans (secondChoice _ (Includes.apply sub yes))
termination_by structural path

def cellIntro {p q : Program 3} (path : Includes p q) {s u g l r : Term n}
    (yes : Proof Δ (.eq (.ternary p (Stock.cellTerm s u g l r)
      (.unary (scan q) l) (.unary (scan q) r)) .one)) :
    Proof Δ (provesAt q (Stock.cellTerm s u g l r) g) :=
  enter ((cell q s u g l r).eqTrans (path.apply yes)) (cellContext _ _ _ _ _)

def enabled (test rule : Program 3) (x g : Term n) :=
  Formula.conj (.eq (ctx x) g) (.eq (branchValue test rule x) .one)

def rootEnabled {q : Program 3} {x g : Term n} (h : Proof Δ (provesAt q x g)) :
    Proof Δ (enabled q q x g) :=
  .conjIntro (.conjLeft (recover h)) (openAccepted (.conjRight (recover h)))

def alternative {a b q : Program 3} {x g : Term n} {R : Formula n}
    (ok : Proof Δ (enabled (eitherP a b) q x g))
    (left : Proof Δ (.imp (enabled a q x g) R))
    (right : Proof Δ (.imp (enabled b q x g) R)) : Proof Δ R := by
  have value := (branchEq a b x (.unary (scan q) (lhs x))
    (.unary (scan q) (rhs x))).symmEq.eqTrans (Proof.conjRight ok)
  exact chooseCases value
    (.impIntro (.impElim (PRA.under _ left) (.conjIntro (PRA.under _ (.conjLeft ok)) assumeEq)))
    (.impIntro (.impElim (PRA.under _ right) (.conjIntro (PRA.under _ (.conjLeft ok)) assumeEq)))

def transport {q : Program 3} {x y g h : Term n} (eq : Proof Δ (.eq x y))
    (same : Proof Δ (.eq g h)) (ok : Proof Δ (provesAt q y h)) :
    Proof Δ (provesAt q x g) := (mapTwo (checkAt q) eq same).eqTrans ok

def cut {q : Program 3} (path : Includes cutRule q) {a g l r : Term n}
    (left : Proof Δ (provesAt q l (push a g)))
    (right : Proof Δ (provesAt q r (deniedCtx a g))) :
    Proof Δ (provesAt q (cutCell a g l r) g) :=
  cellIntro path (cutIntro left right)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
