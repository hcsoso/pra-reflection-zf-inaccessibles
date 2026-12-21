import TimeTravelZF.CertificateFoldArgs

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

variable {j c : Term n}

def onTag (j a b c d : Term n) :=
  Term.ternary .ifZero j a (.ternary .ifZero (.unary .pred j) b
    (.ternary .ifZero (.unary .pred (.unary .pred j)) c d))

def firstCase (a b c d : Term n) : Proof Δ (.eq (onTag .zero a b c d) a) := zeroBranch _ _
def secondCase (a b c d : Term n) : Proof Δ (.eq (onTag .one a b c d) b) :=
  (succBranch _ _ _).eqTrans ((mapThree .ifZero (predSucc _) (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
def thirdCase (a b c d : Term n) : Proof Δ (.eq (onTag (.numeral 2) a b c d) c) :=
  (succBranch _ _ _).eqTrans ((mapThree .ifZero (predSucc _) (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero
      ((mapOne .pred (predSucc _)).eqTrans (predSucc _)) (.refl _) (.refl _)).eqTrans (zeroBranch _ _))))
def fourthCase (a b c d : Term n) : Proof Δ (.eq (onTag (.numeral 3) a b c d) d) :=
  (succBranch _ _ _).eqTrans ((mapThree .ifZero (predSucc _) (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero
      ((mapOne .pred (predSucc _)).eqTrans (predSucc _)) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))

def chooseSide (s : Term n) (f : Bool → Term n) := Term.ternary .ifZero s (f false) (f true)

def chooseEq (back : Bool) (f : Bool → Term n) :
    Proof Δ (.eq (chooseSide (tag back) f) (f back)) := by
  cases back with
  | false => exact zeroBranch _ _
  | true => exact succBranch _ _ _

def branchAt (back : Bool) (w g d x y i j a b c p : Term n) :=
  onTag j .zero
    (pack w (negCtx g (formula back d x y a) (formula (!back) d x y a)) d x y a i (tag (!back)))
    (pack w (andCtx g (formula back d x y b) (formula back d x y c)) d x y
      (.ternary .ifZero p b c) i (tag back))
    (pack w (exCtx g (formula back (.unary .succ d) x y a)) (.unary .succ d) x y a
      (.unary .succ i) (tag back))

def branch : Term 13 := chooseSide (.var 6) (fun back =>
  branchAt back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 7) (.var 8) (.var 9) (.var 10) (.var 11))

theorem branchSub (w g d x y i s j a b c p : Term n) :
    branch.subst (args w g d x y i s j a b c p .zero) =
      chooseSide s (fun back => branchAt back w g d x y i j a b c p) := by
  simp only [branch,chooseSide,branchAt,onTag,pack,Traverse.pack,negCtx,andCtx,exCtx,
    existsCode,outerCtx,Assembly.conj,Assembly.neg,arrow,bottom,cons,TreeScan.Travel.pair,Atomic.tag,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    formulaSub,numberSubst,Term.subst,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true]
  rfl

def down (back : Bool) (h : Fields Δ r w g d x y (cons j a) i (tag back))
    (l : Proof Δ (.eq (fst a) b)) (u : Proof Δ (.eq (snd a) c)) (p : Term n) :
    Proof Δ (.eq (.binary (descend branch) p r) (branchAt back w g d x y i j a b c p)) := by
  have e := (descendEq branch r p).eqTrans (replace branch (argsEq h l u p .zero))
  rw [branchSub] at e
  exact e.eqTrans (chooseEq back _)

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path