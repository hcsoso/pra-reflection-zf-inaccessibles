import TimeTravelZF.BookWalkOpen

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
def closeFormula {r : Term n} {i : Nat} (A : F) (h : At Δ r u i (Env.nums w))
    (room : Rename.Room Δ (val (form A)) r u) :
    Proof Δ (.eq (entry true (val (form A)) r u) (label w i A)) := by
  match A with
  | .eq a b =>
    have e := Encode.tag (Δ := Δ) 0 (ident (mk (lit a) (lit b)))
    refine (change true r u e).eqTrans ?_
    exact atom true 0 (by decide) _ r u
  | .mem a b =>
    have e := Encode.tag (Δ := Δ) 1 (ident (mk (lit a) (lit b)))
    refine (change true r u e).eqTrans ?_
    exact atom true 1 (by decide) _ r u
  | .prec a b =>
    have e := Encode.tag (Δ := Δ) 2 (ident (mk (lit a) (lit b)))
    refine (change true r u e).eqTrans ?_
    exact atom true 2 (by decide) _ r u
  | .roof a =>
    have e := Encode.tag (Δ := Δ) 3 (ident (lit a))
    refine (change true r u e).eqTrans ?_
    exact atom true 3 (by decide) _ r u
  | .bank a =>
    have e := Encode.tag (Δ := Δ) 4 (ident (lit a))
    refine (change true r u e).eqTrans ?_
    exact atom true 4 (by decide) _ r u
  | .row t a =>
    have e := Encode.tag (Δ := Δ) 5 (join (ident (num t)) (ident (lit a)))
    refine (change true r u e).eqTrans ?_
    have p := data (Δ := Δ) true 5 (.binary .pairCode (val (num t)) (val (lit a))) r u
    have rowData := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
    refine (rowEq true _ r u rowData).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (h.closeTerm t)
  | .numEq t s =>
    have e := Encode.tag (Δ := Δ) 6 (join (ident (num t)) (ident (num s)))
    refine (change true r u e).eqTrans ?_
    refine (terms true 6 (by decide) _ _ r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.closeTerm t) (h.closeTerm s))
  | .lt t s =>
    have e := Encode.tag (Δ := Δ) 7 (join (ident (num t)) (ident (num s)))
    refine (change true r u e).eqTrans ?_
    refine (terms true 7 (by decide) _ _ r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.closeTerm t) (h.closeTerm s))
  | .neg A =>
    have e := Encode.tag (Δ := Δ) 8 (ident (form A))
    refine (change true r u e).eqTrans ?_
    refine (at8 true _ r u (room.change e)).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact closeFormula A h ((room.change e).below (bodySmaller _ _))
  | .conj A B =>
    have e := Encode.tag (Δ := Δ) 9 (join (ident (form A)) (ident (form B)))
    refine (change true r u e).eqTrans ?_
    refine (at9 true _ _ r u (room.change e)).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact mapTwo .pairCode (closeFormula A h ((room.change e).below (leftSmaller _ _ _)))
      (closeFormula B h ((room.change e).below (rightSmaller _ _ _)))
  | .ex A =>
    have e := Encode.tag (Δ := Δ) 10 (ident (form A))
    refine (change true r u e).eqTrans ?_
    refine (at10 true _ r u (room.change e)).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact closeFormula A h ((room.change e).below (bodySmaller _ _))
  | .exN A =>
    have e := Encode.tag (Δ := Δ) 11 (ident (form A))
    refine (change true r u e).eqTrans ?_
    refine (at11 true _ r u (room.change e)).eqTrans ?_
    refine mapTwo .nodeCode (.refl _) ?_
    exact closeFormula A (h.more (room.change e) (bodySmaller _ _)) ((room.change e).bind (bodySmaller _ _))
termination_by structural A
end Walk
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
