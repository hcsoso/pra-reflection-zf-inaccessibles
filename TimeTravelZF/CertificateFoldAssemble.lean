import TimeTravelZF.CertificateFoldAtomicSub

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

def assembleAt (back : Bool) (w g d x y j a b c p q : Term n) :=
  onTag j (Atomic.emit back w g d x y a)
    (negCode (Descent.room w d) g (formula back d x y a) (formula (!back) d x y a) p)
    (andCode (Descent.room w d) g (formula back d x y b) (formula (!back) d x y b)
      (formula back d x y c) (formula (!back) d x y c) p q)
    (exCode (Descent.room w d) g (formula back (.unary .succ d) x y a)
      (formula (!back) (.unary .succ d) x y a) p)

def assemble : Term 13 := chooseSide (.var 6) (fun back =>
  assembleAt back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12))

set_option maxHeartbeats 600000 in
theorem assembleSub (w g d x y i s j a b c p q : Term n) :
    assemble.subst (args w g d x y i s j a b c p q) =
      chooseSide s (fun back => assembleAt back w g d x y j a b c p q) := by
  simp only [assemble,chooseSide,assembleAt,onTag,negCode,andCode,exCode,negCtx,andCtx,exCtx,
    existsCode,outerCtx,Assembly.conj,Assembly.neg,arrow,bottom,cons,Descent.room,Assembly.row,seq,
    firstCode,atDepth,indexCode,prepend,List.foldr,List.length_cons,List.length_nil,Recover.fresh,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,formulaSub,emitSub,numberSubst,Term.subst]
  rfl

def upEq {j c : Term n} (back : Bool) (h : Fields Δ r w g d x y (cons j a) i (tag back))
    (l : Proof Δ (.eq (fst a) b)) (u : Proof Δ (.eq (snd a) c)) (p q : Term n) :
    Proof Δ (.eq (.ternary (ascend assemble) r p q) (assembleAt back w g d x y j a b c p q)) := by
  have e := (ascendEq assemble r p q).eqTrans (replace assemble (argsEq h l u p q))
  rw [assembleSub] at e
  exact e.eqTrans (chooseEq back _)

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path