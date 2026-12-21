import TimeTravelZF.CertificateFoldDispatch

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

def sides (h : Fields Δ r w g d x y a i s)
    (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a))
    (left : Proof Δ (offered r .zero p)) (right : Proof Δ (offered r .one q)) (back : Bool) :
    Proof Δ (.imp (.eq s (tag back)) (goal back r p q w g d x y a)) := by
  let E := Formula.eq s (tag back)
  have e : Proof (E :: Δ) E := assumeEq
  exact .impIntro (evaluate (i := i) ⟨(h.map (fun z => PRA.under E z)).atSign e,
    PRA.under _ l,PRA.under _ u,PRA.under _ ok,PRA.under _ left,PRA.under _ right⟩)

def localStep : engine.Local := by
  intro j Γ r p q left right
  refine encode (.impIntro (.impIntro (.impIntro (.conjIntro ?_ ?_))))
  · exact sides (Fields.refl r) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
      (PRA.under _ (PRA.under _ (PRA.under _ left))) (PRA.under _ (PRA.under _ (PRA.under _ right))) false
  · exact sides (Fields.refl r) (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
      (PRA.under _ (PRA.under _ (PRA.under _ left))) (PRA.under _ (PRA.under _ (PRA.under _ right))) true

def emit (back : Bool) (w g d x y a i : Term n) :=
  engine.run (pack w g d x y a i (tag back))

def certify (back : Bool) (g d : Term n) (l : Proof Δ (expression w x)) (u : Proof Δ (expression w y))
    (ok : Proof Δ (inForm i a)) :
    Proof Δ (Logic.correct back w g d x y a (emit back w g d x y a i)) :=
  recover back (unpack (.refl _)) (engine.correct localStep _) l u ok

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path