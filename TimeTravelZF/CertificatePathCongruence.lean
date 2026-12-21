import TimeTravelZF.CertificatePathSlide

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
variable {g : Term n}

def formula (i x : Term n) := equals (component i x) (.binary read i .zero)

def instantiate (i : Term n) (h : Proof Δ (.eq (Action.term (.inst t) .zero x) y)) :
    Proof Δ (.eq (instanceOf (formula i x) t) (equals (component i y) (component i t))) := by
  have r := (moveRead (Δ := Δ) i .zero t).eqTrans (componentMove i (Walk.raisedZero t))
  exact (Action.instanceEq _ _).eqTrans ((Action.atom _ _ _ _).eqTrans (pairMove 1 (componentInst i h) r))

def congruence (ctx : Proof Δ (envOk w g)) (i : Term n)
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y))
    (hz : Proof Δ (expression (.unary .succ w) z))
    (sx : Proof Δ (.eq (Action.term (.inst x) .zero z) x))
    (sy : Proof Δ (.eq (Action.term (.inst y) .zero z) x))
    (eq : Row Δ w g (equals x y)) :
    Row Δ w g (equals (component i x) (component i y)) := by
  have low : Proof Δ (lower (.unary .succ w) .one) :=
    withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))
  have pat : Proof Δ (well (.unary .succ w) (formula i z)) :=
    equalsOk (componentOk i hz) (readOk i low)
  have h := instantiate i sx
  have q := instantiate i sy
  have l := componentOk i hx
  have r := componentOk i hy
  have src := (reflRow ctx l).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) h.symmEq))
  have out := replaceRow ctx pat (Translation.moveWell q (equalsOk l r)) eq.check src
  exact ⟨_,out.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) q))⟩

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path