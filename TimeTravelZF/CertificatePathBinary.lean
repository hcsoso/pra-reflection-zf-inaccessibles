import TimeTravelZF.CertificatePathDirect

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

def four (x y u v : Term n) : Fin 4 → Term n :=
  Fin.cases x (Fin.cases y (Fin.cases u (Fin.cases v Fin.elim0)))

def binaryLaw (f : Program 2) : Proof (n := 4) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (.eq (.var 2) (.var 3))
      (.eq (.binary f (.var 0) (.var 2)) (.binary f (.var 1) (.var 3))))) :=
  .impIntro (.impIntro (mapTwo f (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def binaryRow (f : Program 2) (ctx : Proof Δ (envOk w g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (s : Proof Δ (expression w u)) (t : Proof Δ (expression w v))
    (h : Row Δ w g (equals x y)) (k : Row Δ w g (equals u v)) :
    Row Δ w g (equals (bin (program f) x u) (bin (program f) y v)) := by
  have valid : ∀ i, Proof Δ (expression w (four x y u v i)) := by
    intro i
    exact Fin.cases l (Fin.cases r (Fin.cases s (Fin.cases t (fun k => Fin.elim0 k)))) i
  have a := Template.Standard.applyFixed (directValid valid) (fromEnv ctx) (binaryLaw f)
  have z := equalsOk (appTwo f l s) (appTwo f r t)
  have mid := arrowOk (equalsOk s t) z
  exact ⟨_,applyRow ctx z (applyRow ctx mid a.check h.check) k.check⟩

def binAction (r : Action n) (j : Nat) (l : Proof Δ (.eq (r.term d x) u))
    (h : Proof Δ (.eq (r.term d y) v)) :
    Proof Δ (.eq (r.term d (bin j x y)) (bin j u v)) :=
  Template.Root.app r _ _ ((r.link _ _ _).eqTrans (mapTwo .nodeCode l
    ((r.link _ _ _).eqTrans (mapTwo .nodeCode h (r.empty _)))))

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path