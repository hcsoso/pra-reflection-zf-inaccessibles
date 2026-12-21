import TimeTravelZF.CertificatePathExistential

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

def readNeg (back : Bool) (d x y a : Term n) :
    Proof Δ (.eq (formula back d x y (cons .one a)) (Assembly.neg (formula back d x y a))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.negEq a j)).eqTrans
    (negateAction (.inst t) (d := j) (.refl _))
  cases back with
  | false => exact h _ _
  | true => exact (formMove d x (h _ _)).eqTrans (negateAction _ (d := d) (.refl _))

def readAnd (back : Bool) (d x y a b : Term n) :
    Proof Δ (.eq (formula back d x y (split (.numeral 2) a b))
      (Assembly.conj (formula back d x y a) (formula back d x y b))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.andEq a b j)).eqTrans
    (Action.connective _ 1 (by decide) (by decide) _ _ _)
  cases back with
  | false => exact h _ _
  | true => exact (formMove d x (h _ _)).eqTrans (Action.connective _ 1 (by decide) (by decide) _ _ _)

def readEx (back : Bool) (d x y a : Term n) :
    Proof Δ (.eq (formula back d x y (cons (.numeral 3) a))
      (existsCode (formula back (.unary .succ d) x y a))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.exEq a j)).eqTrans
    (Action.binder _ 4 (by decide) _ _)
  cases back with
  | false => exact h _ _
  | true => exact (formMove d x (h _ _)).eqTrans (Action.binder _ 4 (by decide) _ _)

def widthCast (e : Proof Δ (.eq u w)) (h : Proof Δ (invariant w g a b p)) :
    Proof Δ (invariant u g a b p) := by
  have l := (mapTwo Sentence.valid (.refl a) e).eqTrans h.conjLeft
  have r := (mapTwo Sentence.valid (.refl b) e).eqTrans h.conjRight.conjLeft
  refine .conjIntro l (.conjIntro r (.impIntro ?_))
  let H := envOk u g
  have ctx : Proof (H :: Δ) H := .logical (.premise .zero)
  have c := (mapTwo Context.valid (.refl g) (PRA.under H e.symmEq)).eqTrans ctx
  exact ((PRA.under H h.conjRight.conjRight).impElim c).eqTrans
    (mapTwo .nodeCode (PRA.under H e.symmEq) (.refl _))

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path