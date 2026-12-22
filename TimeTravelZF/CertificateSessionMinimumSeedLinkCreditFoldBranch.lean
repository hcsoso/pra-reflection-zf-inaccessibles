import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldCondition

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

namespace RootFold
open Machine hiding Frame Case change dispatch evaluate node down upEq atAnd atAtom atNeg atEx
open Uniform.Fields.Root (baseWidth)
open Uniform.Fields.Root.Scope (Atoms subFormula subEmit)
open Uniform.Fields.Root
set_option maxHeartbeats 1800000
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

variable {j c : Term n}
def branchAt (back : Bool) (w g d x y i j a b c p : Term n) :=
  onTag j .zero
    (pack w (negCtx g (Scope.formula back w d a) (Scope.formula (!back) w d a)) d x y a i (tag (!back)))
    (pack w (andCtx g (Scope.formula back w d b) (Scope.formula back w d c)) d x y
      (.ternary .ifZero p b c) i (tag back))
    (pack w (exCtx g (Scope.formula back w (.unary .succ d) a)) (.unary .succ d) x y a
      (.unary .succ i) (tag back))

def branch : Term 13 := chooseSide (.var 6) (fun back =>
  branchAt back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 7) (.var 8) (.var 9) (.var 10) (.var 11))

theorem branchSub (w g d x y i s j a b c p : Term n) :
    branch.subst (Machine.args w g d x y i s j a b c p .zero) =
      chooseSide s (fun back => branchAt back w g d x y i j a b c p) := by
  simp only [branch,chooseSide,branchAt,onTag,Machine.pack,Traverse.pack,negCtx,andCtx,exCtx,
    existsCode,outerCtx,Assembly.conj,Assembly.neg,arrow,bottom,cons,TreeScan.Travel.pair,Atomic.tag,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    subFormula,numberSubst,Term.subst,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true]
  rfl

def down (back : Bool) (h : Fields Δ r w g d x y (cons j a) i (tag back))
    (l : Proof Δ (.eq (fst a) b)) (u : Proof Δ (.eq (snd a) c)) (p : Term n) :
    Proof Δ (.eq (.binary (descend branch) p r) (branchAt back w g d x y i j a b c p)) := by
  have e := (descendEq branch r p).eqTrans (replace branch (argsEq h l u p .zero))
  rw [branchSub] at e
  exact e.eqTrans (chooseEq back _)

variable (atoms : Atoms)
def assembleAt (back : Bool) (w g d _x _y j a b c p q : Term n) :=
  onTag j (Scope.emit atoms.code back w g d a)
    (negCode (Descent.room (baseWidth w) d) g (Scope.formula back w d a) (Scope.formula (!back) w d a) p)
    (andCode (Descent.room (baseWidth w) d) g (Scope.formula back w d b) (Scope.formula (!back) w d b)
      (Scope.formula back w d c) (Scope.formula (!back) w d c) p q)
    (exCode (Descent.room (baseWidth w) d) g (Scope.formula back w (.unary .succ d) a)
      (Scope.formula (!back) w (.unary .succ d) a) p)

def assemble : Term 13 := chooseSide (.var 6) (fun back =>
  assembleAt atoms back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12))


theorem assembleSub (w g d x y i s j a b c p q : Term n) :
    (assemble atoms).subst (Machine.args w g d x y i s j a b c p q) =
      chooseSide s (fun back => assembleAt atoms back w g d x y j a b c p q) := by
  simp only [assemble,chooseSide,assembleAt,onTag,negCode,andCode,exCode,negCtx,andCtx,exCtx,
    existsCode,outerCtx,Assembly.conj,Assembly.neg,arrow,bottom,cons,Descent.room,Assembly.row,seq,
    firstCode,atDepth,indexCode,prepend,List.foldr,List.length_cons,List.length_nil,Recover.fresh,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,subFormula,subEmit,baseWidth,numberSubst,Term.subst]
  rfl

def upEq {j c : Term n} (back : Bool) (h : Fields Δ r w g d x y (cons j a) i (tag back))
    (l : Proof Δ (.eq (fst a) b)) (u : Proof Δ (.eq (snd a) c)) (p q : Term n) :
    Proof Δ (.eq (.ternary (ascend (assemble atoms)) r p q) (assembleAt atoms back w g d x y j a b c p q)) := by
  have e := (ascendEq (assemble atoms) r p q).eqTrans (replace (assemble atoms) (argsEq h l u p q))
  rw [assembleSub] at e
  exact e.eqTrans (chooseEq back _)


end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
