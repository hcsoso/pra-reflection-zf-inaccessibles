import TimeTravelZF.BoundaryTISpecializeTerm
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open Library.Partial.Walk
variable {r u : Term n} {d : Nat}

def formula (xs : List (Term n)) : Nat → F → Term n
  | _, .eq a b => joinCode 0 (.numeral a) (.numeral b)
  | _, .mem a b => joinCode 1 (.numeral a) (.numeral b)
  | _, .prec a b => joinCode 2 (.numeral a) (.numeral b)
  | _, .roof a => tagTerm 3 (.numeral a)
  | _, .bank a => tagTerm 4 (.numeral a)
  | d, .row t a => joinCode 5 (term xs d t) (.numeral a)
  | d, .numEq t s => joinCode 6 (term xs d t) (term xs d s)
  | d, .lt t s => joinCode 7 (term xs d t) (term xs d s)
  | d, .neg A => tagTerm 8 (formula xs d A)
  | d, .conj A B => joinCode 9 (formula xs d A) (formula xs d B)
  | d, .ex A => tagTerm 10 (formula xs d A)
  | d, .exN A => tagTerm 11 (formula xs (d+1) A)

def atTerm (xs : List (Term n)) (h : At Δ r u d (Env.nums w)) (a : Num) :
    Proof Δ (.eq (Walk.result true (term xs d a) r u)
      (termLabel d (frameOf w xs) a)) :=
  (h.apply true _).eqTrans (termMatch xs d w a)

def walk {d : Nat} {r : Term n} (xs : List (Term n)) (A : F) (h : At Δ r u d (Env.nums w))
    (room : Rename.Room Δ (formula xs d A) r u) :
    Proof Δ (.eq (Walk.entry true (formula xs d A) r u) (label (frameOf w xs) d A)) := by
  match A with
  | .eq a b => exact atom true 0 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .mem a b => exact atom true 1 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .prec a b => exact atom true 2 (by decide) (.binary .pairCode (.numeral a) (.numeral b)) r u
  | .roof a => exact atom true 3 (by decide) (.numeral a) r u
  | .bank a => exact atom true 4 (by decide) (.numeral a) r u
  | .row t a =>
    have p := Walk.data (Δ := Δ) true 5 (.binary .pairCode (term xs d t) (.numeral a)) r u
    have rowData := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
    refine (rowEq true _ r u rowData).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (atTerm xs h t)
  | .numEq t s =>
    refine (terms true 6 (by decide) (term xs d t) (term xs d s) r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm xs h t) (atTerm xs h s))
  | .lt t s =>
    refine (terms true 7 (by decide) (term xs d t) (term xs d s) r u).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (atTerm xs h t) (atTerm xs h s))
  | .neg A =>
    refine (at8 true (formula xs d A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (walk xs A h (room.below (bodySmaller _ _)))
  | .conj A B =>
    refine (at9 true (formula xs d A) (formula xs d B) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (walk xs A h (room.below (leftSmaller _ _ _)))
      (walk xs B h (room.below (rightSmaller _ _ _))))
  | .ex A =>
    refine (at10 true (formula xs d A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _) (walk xs A h (room.below (bodySmaller _ _)))
  | .exN A =>
    refine (at11 true (formula xs (d+1) A) r u room).eqTrans ?_
    exact mapTwo .nodeCode (.refl _)
      (walk xs A (h.more room (bodySmaller _ _)) (room.bind (bodySmaller _ _)))
termination_by structural A

def codeMatch (w : Term n) (xs : List (Term n)) (A : F) :
    Proof Δ (.eq (Walk.code w (formula xs 0 A)) (label (frameOf w xs) 0 A)) :=
  (Walk.start true _ _).eqTrans (walk xs A (beginAt _ _) (Rename.initial _ _))


def returnBody {A B : F} {xs ys : List (Term n)} (i : Term n)
    (link : Proof Δ (.eq (Walk.code w (formula xs 0 (.exN A))) (Walk.code g (formula ys 0 (.exN B))))) :
    Proof Δ (.eq (Walk.code w (formula (i::xs) 0 A))
      (Walk.code g (formula (i::ys) 0 B))) := by
  have l := (codeMatch w xs (.exN A)).symmEq.eqTrans (link.eqTrans (codeMatch g ys (.exN B)))
  exact (codeMatch w (i::xs) A).eqTrans ((Walk.openBoth i l).eqTrans (codeMatch g (i::ys) B).symmEq)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
