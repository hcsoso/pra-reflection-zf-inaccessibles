import TimeTravelZF.CertificatePathCall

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

namespace Traverse
open Translation (split fromTail fromLeft fromRight leftAt rightAt)
variable {e : Term n} {back : Bool}

theorem valueSub (back : Bool) (ρ : Fin m → Term n) (e a : Term m) :
    (value back e a).subst ρ = value back (e.subst ρ) (a.subst ρ) := by
  cases back <;>
    simp only [value,readTerm,depth,firstArg,lastArg,fst,snd,packed,SourceProgram.Checked.combine,
      appCode,cons,TupleSyntax.arithmetic,Walk.Action.term,Walk.left,Walk.value,Walk.Action.mode,
      Walk.parameter,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      Term.subst_one,numberSubst,ite_true,ite_false,Bool.false_eq_true]

def leafP (back : Bool) : Program 5 :=
  Test.term (leaf back (.var 0) (.var 1))

def leafEq (back : Bool) (e a p b q : Term n) :
    Proof Δ (.eq (.app (leafP back) (five e a p b q)) (leaf back e a)) := by
  have s : (leaf back (.var 0) (.var 1) : Term 5).subst (five e a p b q) = leaf back e a := by
    unfold leaf
    rw [Term.subst]
    apply congrArg
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)))))) j <;>
      simp only [Generator.args,Fin.cases_zero,Fin.cases_succ,firstArg,lastArg,base,context,depth,fst,snd,
        Term.subst_unary,Term.subst] <;> rfl
  exact s ▸ (Test.termEq (Δ := Δ) (five e a p b q) (leaf back (.var 0) (.var 1)))

def constantP : Program 5 :=
  Test.term (constant (.var 0))

def constantEq (e a p b q : Term n) :
    Proof Δ (.eq (.app constantP (five e a p b q)) (constant e)) := by
  have s : (constant (.var 0) : Term 5).subst (five e a p b q) = constant e := by
    simp only [constant,zeroProof,Assembly.row,seq,equals,cons,zeroCode,size,Descent.room,base,context,depth,
      fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    rfl
  exact s ▸ (Test.termEq (Δ := Δ) (five e a p b q) (constant (.var 0)))

def singleP (back : Bool) : Program 5 :=
  Test.term (single back (.var 0) (.var 1) (.var 2))

def singleEq (back : Bool) (e a p b q : Term n) :
    Proof Δ (.eq (.app (singleP back) (five e a p b q)) (single back e a p)) := by
  have s : (single back (.var 0) (.var 1) (.var 2) : Term 5).subst (five e a p b q) = single back e a p := by
    unfold single
    rw [Term.subst]
    apply congrArg
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))))) j <;>
      simp only [Successor.args,Fin.cases_zero,Fin.cases_succ,valueSub,base,context,depth,size,Descent.room,Term.subst_binary,fst,snd,
        Term.subst_unary,Term.subst] <;> rfl
  exact s ▸ (Test.termEq (Δ := Δ) (five e a p b q) (single back (.var 0) (.var 1) (.var 2)))

def doubleP (back : Bool) (f : Program 2) : Program 5 :=
  Test.term (double back f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def doubleEq (back : Bool) (f : Program 2) (e a p b q : Term n) :
    Proof Δ (.eq (.app (doubleP back f) (five e a p b q)) (double back f e a p b q)) := by
  have s : (double back f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : Term 5).subst (five e a p b q) = double back f e a p b q := by
    unfold double
    rw [Term.subst]
    apply congrArg
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)))))))) j <;>
      simp only [Binary.args,Fin.cases_zero,Fin.cases_succ,valueSub,base,context,depth,size,Descent.room,Term.subst_binary,fst,snd,
        Term.subst_unary,Term.subst] <;> rfl
  exact s ▸ (Test.termEq (Δ := Δ) (five e a p b q) (double back f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path