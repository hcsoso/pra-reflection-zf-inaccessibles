import TimeTravelZF.CertificatePathNested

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

def reverseEq (i d x y : Term n) :=
  equals (inside i d x y) (projected i d (packed x y))

def pairSlots (x y : Term n) : Fin 2 → Term n :=
  Fin.cases x (Fin.cases y Fin.elim0)

def pairValid (d : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) :
    Admissible Δ (lifted d (pairSlots x y)) (Descent.room w d) := by
  apply admissible
  intro j
  exact Fin.cases l (Fin.cases r (fun k => Fin.elim0 k)) j

def projectPacked (d j x y : Term n) :
    Proof Δ (.eq (projected (.binary .add d j) d (packed x y))
      (component j (packed (raised d x) (raised d y)))) :=
  (projectPlus _ _ _).eqTrans (componentMove _ (raisePair _ _ _))

def forwardEqMove (d x y : Term n) (e : Proof Δ (.eq i t)) :
    Proof Δ (.eq (forwardEq i d x y) (forwardEq t d x y)) :=
  pairMove 1 (projectMove d (packed x y) e) (Template.Root.congr (.inst x) d (projectMove _ _ e))

def forwardEqPlus (d j : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (G : Ambient Δ (Descent.room w d)) :
    Row Δ (Descent.room w d) (G.tail 0) (forwardEq (.binary .add d j) d x y) := by
  have v := pairValid d l r
  refine byIndex (fun k => forwardEq (.binary .add d k) d x y) j ?_ ?_ ?_
  · intro Γ a b e
    exact forwardEqMove d x y (mapTwo .add (.refl _) e)
  · exact (first v G).cast (pairMove 1
      ((projectPacked d .zero x y).symmEq) ((insideZero d x y).symmEq))
  · exact (later v G (.unary .pred j)).cast (pairMove 1
      ((projectPacked d _ x y).symmEq) ((insidePlus d _ x r).symmEq))

def reverseEqMove (d x y : Term n) (e : Proof Δ (.eq i t)) :
    Proof Δ (.eq (reverseEq i d x y) (reverseEq t d x y)) :=
  pairMove 1 (Template.Root.congr (.inst x) d (projectMove _ _ e)) (projectMove d (packed x y) e)

def reverseEqPlus (d j : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (G : Ambient Δ (Descent.room w d)) :
    Row Δ (Descent.room w d) (G.tail 0) (reverseEq (.binary .add d j) d x y) := by
  have v := pairValid d l r
  refine byIndex (fun k => reverseEq (.binary .add d k) d x y) j ?_ ?_ ?_
  · intro Γ a b e
    exact reverseEqMove d x y (mapTwo .add (.refl _) e)
  · exact (firstBack v G).cast (pairMove 1
      ((insideZero d x y).symmEq) ((projectPacked d .zero x y).symmEq))
  · exact (laterBack v G (.unary .pred j)).cast (pairMove 1
      ((insidePlus d _ x r).symmEq) ((projectPacked d _ x y).symmEq))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path