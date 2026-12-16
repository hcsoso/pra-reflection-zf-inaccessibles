import TimeTravelZF.TransferCompare

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Pure
open Script.Scan ZF.Bisimulation

open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


def image (a : Term n) := Term.unary (Source.translate templates) a

def imageNeg (a : Term n) : Proof Δ (.eq (image (negCode a)) (negCode (image a))) :=
  translateNeg (Source.atomP templates.equality) (Source.atomP templates.membership) a

def imageJoin (a b : Term n) :
    Proof Δ (.eq (image (sourceJoin a b)) (sourceJoin (image a) (image b))) :=
  translateJoin (Source.atomP templates.equality) (Source.atomP templates.membership) a b

def imageExists (a : Term n) :
    Proof Δ (.eq (image (existsCode a)) (existsCode (image a))) :=
  translateExists (Source.atomP templates.equality) (Source.atomP templates.membership) a

def imageAtom (j : Nat) (lt : j < 2) (x y : Term n) :
    Proof Δ (.eq (image (joinCode j x y)) (Rename.shapeTerm 0 (Rename.twoSlots x y) (Rename.template j))) := by
  have h : Proof Δ (.eq (image (joinCode j x y))
      (.unary (Source.atomP (Rename.template j)) (Rename.key x y))) := by
    unfold Rename.template
    rw [apply_ite Source.atomP]
    exact Rename.translateAtom (Source.atomP templates.equality) (Source.atomP templates.membership) j lt x y
  exact h.eqTrans (Rename.substituteTemplate _ (Rename.scopedTemplate j) x y)

def atImageAtom (s : Program 2) (j : Nat) (lt : j < 2) (x y r k : Term n)
    (room : Rename.Room Δ (image (joinCode j x y)) r k) :
    Proof Δ (.eq (Rename.entry s (image (joinCode j x y)) r k)
      (image (joinCode j (Rename.act s k r x) (Rename.act s k r y)))) := by
  have h := imageAtom (Δ := Δ) j lt x y
  exact (mapTwo (paramCourse (Renaming.step s)) (mapTwo .pairCode h (.refl r)) (.refl k)).eqTrans
    (((Rename.pureAction s).onTemplate _ (Rename.scopedTemplate j) (room.change h)
      (Rename.pairAction s r k x y)).eqTrans (imageAtom j lt _ _).symmEq)

end TreeScan.Pure
end TimeTravelZF.Aux.Replay.Numeric.Internal
