import TimeTravelZF.CertificatePathReverse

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

def raised (d t : Term n) := Term.binary Substitution.raise d t

def raisedStep (d t : Term n) :
    Proof Δ (.eq (raised (.unary .succ d) t) (Action.term .shift .zero (raised d t))) := by
  let xs := Scan.inputs d (raised d t) t
  exact (recStep d t (.proj 0) (Shift.expr.apply₂ (.proj 1) (.zero 3))).eqTrans
    ((binaryComp Shift.expr (.proj 1) (.zero 3) xs (.equation (.proj 1 xs)) (.equation (.zero xs))).eqTrans
      (Action.shiftTerm _ _))

def listStep := Shift.argsP.apply₂ (.proj (1 : Fin 3)) (.zero 3)
def listLift := Program.recNat (.proj (0 : Fin 1)) listStep
def vector (d t : Term n) := Term.binary listLift d t

def vectorZero (t : Term n) : Proof Δ (.eq (vector .zero t) t) := by
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  exact (recBase t (.proj 0) listStep).eqTrans (.equation (.proj 0 xs))

def vectorStep (d t : Term n) :
    Proof Δ (.eq (vector (.unary .succ d) t) (Action.vector .shift .zero (vector d t))) := by
  let xs := Scan.inputs d (vector d t) t
  exact (recStep d t (.proj 0) listStep).eqTrans
    ((binaryComp Shift.argsP (.proj 1) (.zero 3) xs (.equation (.proj 1 xs)) (.equation (.zero xs))).eqTrans
      (unaryComp .rightCode _ (Scan.slots (vector d t) .zero) (.refl _)))

def vectorMove (r : Action n) (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (r.vector d x) (r.vector d y)) := by
  cases r with
  | shift => exact mapOne .rightCode (mapTwo (scan Shift.step) e (.refl _))
  | inst t => exact mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step) e (.refl _) (.refl _))

def appMove (a b : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (appCode a b x) (appCode a b y)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) e))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path