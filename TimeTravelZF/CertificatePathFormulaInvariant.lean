import TimeTravelZF.CertificatePathAtomVerified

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

/-- The two well-formedness results are available before the parent
has proved validity of the context it passes to this occurrence. -/
def invariant (w g a b p : Term n) :=
  Formula.conj (well w a) (.conj (well w b) (.imp (envOk w g) (checked p w g (arrow a b))))

def applyInvariant (ctx : Proof Δ (envOk w g)) (h : Proof Δ (invariant w g a b p)) :
    Proof Δ (transfer w g a b p) :=
  .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft (h.conjRight.conjRight.impElim ctx))

def atAtom (back : Bool) (g d : Term n)
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (h : Proof Δ (Bounds.inForm i (cons .zero a))) :
    Proof Δ (invariant (Descent.room w d) g (formula back d x y (cons .zero a))
      (formula (!back) d x y (cons .zero a)) (Atomic.emit back w g d x y a)) := by
  have z := Atomic.baseCase back (d := d) (nilEnv _) l r h
  refine .conjIntro z.conjLeft (.conjIntro z.conjRight.conjLeft (.impIntro ?_))
  let H := envOk (Descent.room w d) g
  have ctx : Proof (H :: Δ) H := .logical (.premise .zero)
  exact (Atomic.baseCase back ctx (PRA.under _ l) (PRA.under _ r) (PRA.under _ h)).conjRight.conjRight

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path