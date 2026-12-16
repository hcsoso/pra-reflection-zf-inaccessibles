import TimeTravelZF.BookWalkStart

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
namespace Walk
variable {f u v z : Term n} {ys : Fin 3 → Term n} {P Q : Program 3}
def openFormula {r : Term n} {i : Nat} (A : F) (h : At Δ r u i x)
    (room : Rename.Room Δ (label w (i+1) A) r u) :
    Proof Δ (.eq (entry false (label w (i+1) A) r u) (label (Env.extended true w x) i A)) := by
  match A with
  | .eq a b =>
    exact atom false 0 (by decide) _ r u
  | .mem a b =>
    exact atom false 1 (by decide) _ r u
  | .prec a b =>
    exact atom false 2 (by decide) _ r u
  | .roof a =>
    exact atom false 3 (by decide) _ r u
  | .bank a =>
    exact atom false 4 (by decide) _ r u
  | .row t a =>
    refine (rowEq false _ r u (data false 5 _ r u)).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (h.openTerm w t)
  | .numEq t s =>
    refine (terms false 6 (by decide) _ _ r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.openTerm w t) (h.openTerm w s))
  | .lt t s =>
    refine (terms false 7 (by decide) _ _ r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.openTerm w t) (h.openTerm w s))
  | .neg A =>
    refine (at8 false _ r u room).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact openFormula A h (room.below (bodySmaller _ _))
  | .conj A B =>
    refine (at9 false _ _ r u room).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact mapTwo .pairCode (openFormula A h (room.below (leftSmaller _ _ _)))
      (openFormula B h (room.below (rightSmaller _ _ _)))
  | .ex A =>
    refine (at10 false _ r u room).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact openFormula A h (room.below (bodySmaller _ _))
  | .exN A =>
    refine (at11 false _ r u room).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact openFormula A (h.more room (bodySmaller _ _)) (room.bind (bodySmaller _ _))
termination_by structural A
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
