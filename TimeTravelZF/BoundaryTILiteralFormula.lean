import TimeTravelZF.BoundaryTILiteralTerm
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}

open Library.Encode (val)
open Source.Quote (form)
open Library.Partial.Walk
variable {r u w g : Term n} {d : Nat}

def formula (i : Term n) : Nat → F → Term n
  | _, .eq a b => joinCode 0 (.numeral a) (.numeral b)
  | _, .mem a b => joinCode 1 (.numeral a) (.numeral b)
  | _, .prec a b => joinCode 2 (.numeral a) (.numeral b)
  | _, .roof a => tagTerm 3 (.numeral a)
  | _, .bank a => tagTerm 4 (.numeral a)
  | d, .row t a => joinCode 5 (term d i t) (.numeral a)
  | d, .numEq t s => joinCode 6 (term d i t) (term d i s)
  | d, .lt t s => joinCode 7 (term d i t) (term d i s)
  | d, .neg A => tagTerm 8 (formula i d A)
  | d, .conj A B => joinCode 9 (formula i d A) (formula i d B)
  | d, .ex A => tagTerm 10 (formula i d A)
  | d, .exN A => tagTerm 11 (formula i (d+1) A)

def atTerm (i : Term n) (h : At Δ r u d (Env.nums w)) (a : Num) :
    Proof Δ (.eq (Walk.result true (term d i a) r u)
      (termLabel d (Env.extended true w i) a)) :=
  (h.apply true _).eqTrans (termMatch d i w a)

def walk {d : Nat} {r : Term n} (i : Term n) (A : F) (h : At Δ r u d (Env.nums w))
    (room : Rename.Room Δ (formula i d A) r u) :
    Proof Δ (.eq (Walk.entry true (formula i d A) r u) (label (Env.extended true w i) d A)) := by
  match A with
  | .eq a b => exact atom true 0 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .mem a b => exact atom true 1 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .prec a b => exact atom true 2 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .roof a => exact atom true 3 (by decide) (.numeral a) r u
  | .bank a => exact atom true 4 (by decide) (.numeral a) r u
  | .row t a =>
    have p := Walk.data (Δ := Δ) true 5 (.binary .pairCode (term d i t) (.numeral a)) r u
    have rowData := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
    refine (rowEq true _ r u rowData).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (atTerm i h t)
  | .numEq t s =>
    refine (terms true 6 (by decide) (term d i t) (term d i s) r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm i h t) (atTerm i h s))
  | .lt t s =>
    refine (terms true 7 (by decide) (term d i t) (term d i s) r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm i h t) (atTerm i h s))
  | .neg A =>
    refine (at8 true (formula i d A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (walk i A h (room.below (bodySmaller _ _)))
  | .conj A B =>
    refine (at9 true (formula i d A) (formula i d B) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (walk i A h (room.below (leftSmaller _ _ _)))
      (walk i B h (room.below (rightSmaller _ _ _))))
  | .ex A =>
    refine (at10 true (formula i d A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (walk i A h (room.below (bodySmaller _ _)))
  | .exN A =>
    refine (at11 true (formula i (d+1) A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _)
      (walk i A (h.more room (bodySmaller _ _)) (room.bind (bodySmaller _ _)))
termination_by structural A

def codeMatch (w i : Term n) (A : F) :
    Proof Δ (.eq (Walk.code w (formula i 0 A)) (label (Env.extended true w i) 0 A)) :=
  (Walk.start true _ _).eqTrans (walk i A (beginAt _ _) (Rename.initial _ _))

def returnBody {A B : F} (i : Term n)
    (link : Proof Δ (.eq (Walk.code w (val (form (.exN A)))) (Walk.code g (val (form (.exN B)))))) :
    Proof Δ (.eq (Walk.code w (formula i 0 A))
      (Walk.code (Env.extended true g i) (val (form B)))) := by
  have l := (codeEq w (.exN A)).symmEq.eqTrans (link.eqTrans (codeEq g (.exN B)))
  exact (codeMatch w i A).eqTrans ((Walk.openBoth i l).eqTrans (codeEq _ _).symmEq)

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
