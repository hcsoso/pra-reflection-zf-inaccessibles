import TimeTravelZF.BoundaryTISpecializeProgram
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

open TreeScan.Travel TreeScan.Travel.Agreement
open Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {u f x c v : Term n} {xs : List (Term n)}

def atomShape (j : Nat) (lo : j ≤ 7) (p q : Term n) :
    Proof Δ (compatible (tagTerm j p) (tagTerm j q)) := by
  have small := Raise.numeralLe (Δ := Δ) j 7 lo
  have l := headEq (Δ := Δ) (.numeral j) p
  have r := headEq (Δ := Δ) (.numeral j) q
  have left := Signature.atom (replaceBound (.refl _) l.symmEq small)
  have right := Signature.atom (replaceBound (.refl _) r.symmEq small)
  exact .conjIntro ((Proof.conjLeft left).eqTrans ((mapTwo .nodeCode (l.eqTrans r.symmEq)
    (.refl _)).eqTrans (Proof.conjLeft right).symmEq))
    ((Proof.conjRight left).eqTrans (Proof.conjRight right).symmEq)

def shape (xs ys : List (Term n)) (d e : Nat) (A : F) :
    Proof Δ (compatible (formula xs d A) (formula ys e A)) := by
  match A with
  | .eq .. => exact atomShape 0 (by decide) _ _
  | .mem .. => exact atomShape 1 (by decide) _ _
  | .prec .. => exact atomShape 2 (by decide) _ _
  | .roof .. => exact atomShape 3 (by decide) _ _
  | .bank .. => exact atomShape 4 (by decide) _ _
  | .row .. => exact atomShape 5 (by decide) _ _
  | .numEq .. => exact atomShape 6 (by decide) _ _
  | .lt .. => exact atomShape 7 (by decide) _ _
  | .neg a => exact Signature.negate (shape xs ys d e a)
  | .conj a b => exact Signature.both (shape xs ys d e a) (shape xs ys d e b)
  | .ex a => exact Signature.bind (Raise.numeralLe 10 10 (by decide)) (shape xs ys d e a)
  | .exN a => exact Signature.bind (Raise.numeralLe 10 11 (by decide)) (shape xs ys (d+1) (e+1) a)
termination_by structural A

def staticShape (xs : List (Term n)) (d : Nat) (A : F) :
    Proof Δ (compatible (formula xs d A) (val (form A))) :=
  Links.join (shape xs [] d 0 A) (Links.formulaEq (formulaQuote 0 A).symmEq)

def staticLink (w : Term n) (xs : List (Term n)) (A : F) :
    Proof Δ (agreement w (frameOf w xs) (formula xs 0 A) (val (form A))) :=
  (codeMatch w xs A).eqTrans (Walk.codeEq _ _).symmEq

def binder (w : Term n) (xs : List (Term n)) (A : F) (i : Term n) :
    Proof Δ (agreement w (Env.extended true w i) (formula (i::xs) 0 A) (formula xs 1 A)) := by
  have link := staticLink (Δ := Δ) w xs (.exN A)
  have e : Proof Δ (.eq (val (form (.exN A))) (tagTerm 11 (val (form A)))) :=
    Encode.tag 11 (Encode.ident _)
  have h := link.eqTrans (mapTwo (Walk.run true) e (.refl _))
  have a := Fusion.Form.openBoth (f := formula xs 1 A) i h
  exact (staticLink w (i::xs) A).eqTrans a.symmEq


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
