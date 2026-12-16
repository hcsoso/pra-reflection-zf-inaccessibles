import TimeTravelZF.OrientAtomic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def aligned (i j a b : Term n) := Formula.imp (Formula.eq a b).neg
  (.imp (Formula.conj (.eq i a) (.eq j b)).neg (.conj (.eq j a) (.eq i b)))

def sameEq {i j : Term n} (u : Proof Δ (.eq i a)) (v : Proof Δ (.eq j b)) :
    Proof Δ (.eq (same i j) (same a b)) :=
  mapOne (Source.render templates) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode u v))

def related {i j : Term n} (h : Proof Δ (aligned i j a b)) (x y : Term n) :
    Proof Δ (Orient.related (triple i j x y) a b) := by
  refine .impIntro (.impIntro ?_)
  let P := (Formula.eq a b).neg
  let Q := (present (triple i j x y) (same a b)).neg
  have miss : Proof (Q :: P :: Δ) (Formula.conj (.eq i a) (.eq j b)).neg := by
    refine .impIntro (.impElim (.logical (.premise (.succ .zero))) ?_)
    have e : Proof (.conj (.eq i a) (.eq j b) :: Q :: P :: Δ)
        (.conj (.eq i a) (.eq j b)) := .logical (.premise .zero)
    exact memTransport (.refl _) (sameEq (.conjLeft e) (.conjRight e)).symmEq (presentHead _ _)
  have back := Proof.impElim (Proof.impElim (PRA.under Q (PRA.under P h))
    (.logical (.premise (.succ .zero)))) miss
  exact memTransport (.refl _) (sameEq (.conjRight back) (.conjLeft back)).symmEq (presentHead _ _)

def atomStep {m i j c : Term n} (h : Orient.Rules q) (s : Source.Clause.Rel)
    (room : Room Δ x y m r i j (joinCode (Orient.tag s) a b) (joinCode (Orient.tag s) c d))
    (left : Proof Δ (aligned i j a c)) (right : Proof Δ (aligned i j b d)) :
    Proof Δ (valid q x y m r i j (joinCode (Orient.tag s) a b) (joinCode (Orient.tag s) c d)) := by
  have ok := Orient.atomAt h s (related left _ _) (related right _ _)
  cases s with
  | eq => exact Close.rawMove (atEq room.toPosition _ _) (.refl _) ok
  | mem => exact Close.rawMove (atMem room.toPosition _ _) (.refl _) ok

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
