import TimeTravelZF.CertificatePathAccepted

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

namespace Successor

def inputs (w g x y p : Term n) :=
  [accepted w g x y p, envOk w g]

def assemble (w g x y p : Term n) :
    Equality (inputs w g x y p) w g (unary .succ x) (unary .succ y) := by
  let Γ := inputs w g x y p
  have ctx : Proof Γ (envOk w g) := .logical (.premise (.succ .zero))
  have l : Proof Γ (accepted w g x y p) := .logical (.premise .zero)
  exact Equality.succ ctx (extract l)

def code : Term 5 := (assemble (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).proof.code
def machine : Program 5 := Test.term code

def law (w g x y p c : Term n) :=
  Formula.imp (envOk w g) (.imp (accepted w g x y p)
    (accepted w g (unary .succ x) (unary .succ y) c))

def schema (c : Term 5) := law (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) c

def derivation : Proof [] (schema code) :=
  .impIntro (.impIntro ((assemble (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).accept))

theorem specialize (c : Term 5) (ρ : Fin 5 → Term n) :
    (schema c).subst ρ = law (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (c.subst ρ) := by
  simp only [schema,law,accepted,envOk,expression,checked,seq,equals,unary,appCode,cons,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    numberSubst,Term.subst]

def args (w g x y p : Term n) : Fin 5 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases x (Fin.cases y (Fin.cases p Fin.elim0))))

def run (ctx : Proof Δ (envOk w g)) (l : Proof Δ (accepted w g x y p)) :
    Proof Δ (accepted w g (unary .succ x) (unary .succ y)
      (.app machine (args w g x y p))) := by
  let ρ := args w g x y p
  have h := PRA.Specialize.closed (Δ := Δ) ρ derivation
  rw [specialize] at h
  exact changeCode (Test.termEq ρ code) ((h.impElim ctx).impElim l)

end Successor

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path