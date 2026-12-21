import TimeTravelZF.CertificateFoldBranch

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

theorem readSub (back : Bool) (ρ : Fin m → Term n) (d x y a : Term m) :
    (readTerm back d x y a).subst ρ =
      readTerm back (d.subst ρ) (x.subst ρ) (y.subst ρ) (a.subst ρ) := by
  cases back <;> simp only [readTerm,TupleSyntax.arithmetic,packed,SourceProgram.Checked.combine,
    appCode,cons,Action.term,Action.mode,Walk.left,Walk.value,Walk.parameter,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,
    ite_true,Bool.false_eq_true,ite_false]

theorem atomicSub (f back : Bool) (ρ : Fin m → Term n) (w g d x y a b : Term m) :
    (Atomic.proofAt f back w g d x y a b).subst ρ =
      Atomic.proofAt f back (w.subst ρ) (g.subst ρ) (d.subst ρ) (x.subst ρ)
        (y.subst ρ) (a.subst ρ) (b.subst ρ) := by
  unfold Atomic.proofAt
  rw [Term.subst]
  apply congrArg
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)))))))) j <;>
    simp only [Atomic.args,Fin.cases_zero,Fin.cases_succ,readSub,Traverse.emit,Traverse.run,
      Traverse.pack,TreeScan.Travel.pair,Descent.room,Term.subst_binary] <;> rfl

theorem emitSub (back : Bool) (ρ : Fin m → Term n) (w g d x y a : Term m) :
    (Atomic.emit back w g d x y a).subst ρ =
      Atomic.emit back (w.subst ρ) (g.subst ρ) (d.subst ρ) (x.subst ρ)
        (y.subst ρ) (a.subst ρ) := by
  simp only [Atomic.emit,Term.subst_ternary,atomicSub,hd,tl,lhsAt,rhsAt,fst,snd,Term.subst_unary]

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path