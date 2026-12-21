import TimeTravelZF.CertificateFoldVerified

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

open ArityProgram (formulaArity)

def truth (a y : Term n) := instanceOf (.unary ClaimCode.truthP a) y
def body (a y : Term n) := Action.form (.inst y) .one (TupleSyntax.translated a .one)
def opened (a x y : Term n) := instanceOf (body a y) x

def truthEq (ok : Proof Δ (inForm i a)) :
    Proof Δ (.eq (.unary ClaimCode.truthP a) (TupleSyntax.translated a .zero)) := by
  let ρ : Fin 1 → Term n := Fin.cases a Fin.elim0
  have nz := Script.Scan.needLive ok
  have e := (zeroCases (.unary formulaArity a)).impElim nz
  exact takeSucc _ _ _ ρ e
    (binaryComp Projected.formP _ _ ρ (.equation (.proj 0 ρ)) (.equation (.zero ρ)))

def readTruth (y : Term n) (ok : Proof Δ (inForm i a)) :
    Proof Δ (.eq (truth a y) (Action.form (.inst y) .zero (TupleSyntax.translated a .zero))) :=
  (Action.instanceEq _ _).eqTrans (formMove _ _ (truthEq ok))

def readExists (y : Term n) (ok : Proof Δ (inForm i (cons (.numeral 3) a))) :
    Proof Δ (.eq (truth (cons (.numeral 3) a) y) (existsCode (body a y))) :=
  (readTruth y ok).eqTrans ((formMove _ _ (TupleSyntax.exEq a .zero)).eqTrans
    (Action.binder _ 4 (by decide) _ _))

def atRoot (back : Bool) (ctx : Proof Δ (envOk w g))
    (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (transfer w g (formula back .zero x y a) (formula (!back) .zero x y a)
      (emit back w g .zero x y a i)) :=
  applyInvariant ctx (widthCast (addZero w).symmEq (certify back g .zero l u ok))

def toPacked (ctx : Proof Δ (envOk w g))
    (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (transfer w g (opened a x y) (truth a (packed x y))
      (emit true w g .zero x y a i)) :=
  retarget (Action.instanceEq _ _) (readTruth _ ok) (atRoot true ctx l u ok)

def fromPacked (ctx : Proof Δ (envOk w g))
    (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (transfer w g (truth a (packed x y)) (opened a x y)
      (emit false w g .zero x y a i)) :=
  retarget (readTruth _ ok) (Action.instanceEq _ _) (atRoot false ctx l u ok)

def repack (ctx : Proof Δ (envOk w g)) (l : Proof Δ (expression w x))
    (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a))
    (h : Row Δ w g (opened a x y)) : Row Δ w g (truth a (packed x y)) := by
  have z := toPacked ctx l u ok
  exact ⟨_,applyRow ctx z.conjRight.conjLeft z.conjRight.conjRight h.check⟩

def reopen (ctx : Proof Δ (envOk w g)) (l : Proof Δ (expression w x))
    (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a))
    (h : Row Δ w g (truth a (packed x y))) : Row Δ w g (opened a x y) := by
  have z := fromPacked ctx l u ok
  exact ⟨_,applyRow ctx z.conjRight.conjLeft z.conjRight.conjRight h.check⟩

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path