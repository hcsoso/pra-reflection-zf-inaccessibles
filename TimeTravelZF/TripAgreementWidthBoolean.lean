import TimeTravelZF.TripAgreementWidthLaunch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

open WidthScan.Compiler (rawValid moveRaw recodeForm)
open Source.Matrix (ctxP cons first second leftF rightF child)
open WidthScan.Compiler.Selection (Fit OK branchAt)
variable {x y c d w : Term n}

def negative (sc : Proof Δ (fitsAt w b)) (prev : Proof Δ (rawValid l w)) :
    Proof Δ (rawValid (.binary Source.Matrix.negative
      (Compare.state x y (negCode a) (negCode b)) l) w) := by
  let xs := Compare.call x y (negCode a) (negCode b) l
  have body := (moreEq (Compare.secondFormula (Δ := Δ) x y (negCode a) (negCode b) l)).eqTrans (tailEq _ _)
  have eq := unaryComp (Source.render templates) _ xs body
  exact WidthScan.Compiler.flip (B := child) eq ctxP (WidthScan.Compiler.render sc)
    (moveRaw (Compare.childEq x y (negCode a) (negCode b) l).symmEq (.refl _) prev)

def conjunction (sc : Proof Δ (fitsAt w c)) (sd : Proof Δ (fitsAt w d))
    (left : Proof Δ (rawValid l w)) (right : Proof Δ (rawValid r w)) :
    Proof Δ (rawValid (.binary Source.Matrix.conjunction
      (Compare.state x y (sourceJoin a b) (sourceJoin c d)) (.binary .pairCode l r)) w) := by
  let i := sourceJoin a b
  let j := sourceJoin c d
  let k := Term.binary .pairCode l r
  let xs := Compare.call x y i j k
  let grew := cons (leftF first) (cons (rightF first) ctxP)
  have pair := (moreEq (Compare.secondFormula (Δ := Δ) x y i j k)).eqTrans (tailEq _ _)
  have sub := Compare.childEq (Δ := Δ) x y i j k
  have L : Fit Δ xs w (leftF second) := recodeForm (unaryComp (Source.render templates) _ xs
    ((unaryComp .leftCode _ xs pair).eqTrans (pairFields.left c d))) (WidthScan.Compiler.render sc)
  have R : Fit Δ xs w (rightF second) := recodeForm (unaryComp (Source.render templates) _ xs
    ((unaryComp .rightCode _ xs pair).eqTrans (pairFields.right c d))) (WidthScan.Compiler.render sd)
  exact WidthScan.Compiler.Emit.unpackAt (leftF first) (rightF first) ctxP (branchAt grew L R
    (WidthScan.Compiler.weaken ((unaryComp .leftCode _ xs sub).eqTrans (pairFields.left l r))
      (Source.Clause.extend (leftF second) grew) left)
    (WidthScan.Compiler.weaken ((unaryComp .rightCode _ xs sub).eqTrans (pairFields.right l r))
      (Source.Clause.extend (rightF second) grew) right))

def atEntry (h : Proof Δ (.eq (z.lhs s t a) l)) (g : Proof Δ (.eq (z.rhs s t a) r))
    (eq : Proof Δ (.eq (Compare.entry l r z.r (Compare.key z.x z.y z.m)) b))
    (ok : Proof Δ (rawValid b z.d)) : Proof Δ (goal s t z a) :=
  moveRaw ((mapTwo (paramCourse Compare.step)
    (mapTwo .pairCode (mapTwo .pairCode h g) (.refl z.r)) (.refl _)).eqTrans eq).symmEq (.refl _) ok

def neg (h : Data Δ s t z (negCode a)) (prev : Proof Δ (goal s t z.turn a)) :
    Proof Δ (goal s t z (negCode a)) := by
  have e := negEq h.toInfo
  have room := roomChange h.room e.fst e.snd
  exact atEntry e.fst e.snd (Compare.atNeg room.toPosition _ _ room.fit)
    (negative (negChild h).left prev)

def join (h : Data Δ s t z (sourceJoin a b)) (left : Proof Δ (goal s t z a))
    (right : Proof Δ (goal s t z b)) : Proof Δ (goal s t z (sourceJoin a b)) := by
  have e := joinEq h.toInfo
  have room := roomChange h.room e.fst e.snd
  have kids := children h
  exact atEntry e.fst e.snd (Compare.atJoin room.toPosition _ _ _ _ room.fit)
    (conjunction kids.1.right kids.2.right left right)

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
