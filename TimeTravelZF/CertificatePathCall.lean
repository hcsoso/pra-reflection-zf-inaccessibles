import TimeTravelZF.CertificatePathCombine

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

def call (f : Program 5) (s a p b q : Program 2) :=
  Program.comp f (.cons s (.cons a (.cons p (.cons b (.cons q .nil)))))

def five (e a p b q : Term n) : Fin 5 → Term n :=
  Fin.cases e (Fin.cases a (Fin.cases p (Fin.cases b (Fin.cases q Fin.elim0))))

def callEq (f : Program 5) {s l h r k : Program 2} {ρ : Fin 2 → Term n}
    (hs : Proof Δ (.eq (.app s ρ) e)) (hl : Proof Δ (.eq (.app l ρ) a))
    (hh : Proof Δ (.eq (.app h ρ) p)) (hr : Proof Δ (.eq (.app r ρ) b))
    (hk : Proof Δ (.eq (.app k ρ) q)) :
    Proof Δ (.eq (.app (call f s l h r k) ρ) (.app f (five e a p b q))) := by
  let ps : Arguments 2 5 := .cons s (.cons l (.cons h (.cons r (.cons k .nil))))
  refine Proof.replaceArgs (f := f) (xs := argumentTerms ρ ps)
    (ys := five e a p b q) (.equation (.comp _ ps ρ)) ?_
  intro j
  exact Fin.cases hs (Fin.cases hl (Fin.cases hh (Fin.cases hr (Fin.cases hk (fun k => Fin.elim0 k))))) j

def base (e : Term n) := fst (fst e)
def context (e : Term n) := snd (fst e)
def depth (e : Term n) := fst (snd e)
def firstArg (e : Term n) := fst (snd (snd e))
def lastArg (e : Term n) := snd (snd (snd e))
def size (e : Term n) := Descent.room (base e) (depth e)
def value (back : Bool) (e a : Term n) :=
  readTerm back (depth e) (firstArg e) (lastArg e) a

def leaf (back : Bool) (e a : Term n) :=
  Term.app (Generator.machine back)
    (Generator.args (base e) (context e) (depth e) a (firstArg e) (lastArg e))
def constant (e : Term n) := zeroProof (size e) (context e)
def single (back : Bool) (e a p : Term n) :=
  Term.app Successor.machine (Successor.args (size e) (context e) (value back e a) (value (!back) e a) p)
def double (back : Bool) (f : Program 2) (e a p b q : Term n) :=
  Term.app (Binary.machine f) (Binary.args (size e) (context e) (value back e a) (value (!back) e a)
    p (value back e b) (value (!back) e b) q)

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path