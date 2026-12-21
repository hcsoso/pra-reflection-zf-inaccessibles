import TimeTravelZF.CertificatePathAtomicRead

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

namespace Atomic

def relation (f : Bool) (x y : Term n) := if f then less x y else equals x y

def link (f : Bool) (ctx : Proof Δ (envOk w g)) (l : Equality Δ w g x y) (r : Equality Δ w g u v) :
    Link Δ w g (relation f x u) (relation f y v) := by
  cases f with
  | false => exact equalLink ctx l r
  | true => exact lessLink ctx l r


def inputs (w g x y p u v q : Term n) :=
  [accepted w g u v q, accepted w g x y p, envOk w g]

def assemble (f : Bool) (w g x y p u v q : Term n) :
    Link (inputs w g x y p u v q) w g (relation f x u) (relation f y v) := by
  let Γ := inputs w g x y p u v q
  have ctx : Proof Γ (envOk w g) := .logical (.premise (.succ (.succ .zero)))
  have l : Proof Γ (accepted w g x y p) := .logical (.premise (.succ .zero))
  have r : Proof Γ (accepted w g u v q) := .logical (.premise .zero)
  exact link f ctx (extract l) (extract r)

def code (f : Bool) : Term 8 := (assemble f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)).proof.code
def machine (f : Bool) : Program 8 := Test.term (code f)

def law (f : Bool) (w g x y p u v q c : Term n) :=
  Formula.imp (envOk w g) (.imp (accepted w g x y p) (.imp (accepted w g u v q)
    (transfer w g (relation f x u) (relation f y v) c)))

def schema (f : Bool) (c : Term 8) := law f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) c

def derivation (f : Bool) : Proof [] (schema f (code f)) :=
  .impIntro (.impIntro (.impIntro (assemble f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)).accept))

theorem specialize (f : Bool) (c : Term 8) (ρ : Fin 8 → Term n) :
    (schema f c).subst ρ = law f (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (c.subst ρ) := by
  cases f <;> simp only [schema,law,accepted,transfer,envOk,expression,well,checked,seq,arrow,relation,
    less,Assembly.neg,bottom,equals,bin,appCode,cons,zeroCode,Bool.false_eq_true,ite_false,ite_true,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    numberSubst,Term.subst]

def args (w g x y p u v q : Term n) : Fin 8 → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases x (Fin.cases y (Fin.cases p (Fin.cases u (Fin.cases v (Fin.cases q Fin.elim0)))))))

def run (f : Bool) (ctx : Proof Δ (envOk w g)) (l : Proof Δ (accepted w g x y p))
    (r : Proof Δ (accepted w g u v q)) :
    Proof Δ (transfer w g (relation f x u) (relation f y v)
      (.app (machine f) (args w g x y p u v q))) := by
  let ρ := args w g x y p u v q
  have h := PRA.Specialize.closed (Δ := Δ) ρ (derivation f)
  rw [specialize] at h
  exact recode (Test.termEq ρ (code f)) (((h.impElim ctx).impElim l).impElim r)

end Atomic

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path