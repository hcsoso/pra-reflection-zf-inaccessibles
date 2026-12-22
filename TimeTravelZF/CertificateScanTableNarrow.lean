import TimeTravelZF.CertificateScanTableCheck

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 170000
set_option pp.maxSteps 310

open Template (pairMove)
open Pattern (Slots)
variable {x g : Term m}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming restriction → restrictionOf
open Inaccessible.Induction.Provenance

def shapeOfCell (x g : Term m) :=
  Formula.eq x (unaryCell 1 (TreeScan.argument x) g (TreeScan.lhs x))

structure DirectFits (S : Slot n) (x g : Term m) : Prop where
  tests : NodeFits S x g
  gate : GateFits S
  argument : termPeak (TreeScan.argument x) < S.arity
  cell : formulaPeak (shapeOfCell x g) < S.arity
  subset : formulaPeak (TreeScan.Travel.sub (TreeScan.argument x) g) < S.arity
  cut : peak cutRule < S.arity
  unpack : peak unpackRule < S.arity
  witness : peak witnessRule < S.arity

def sameConj (σ : Slots n m) {A B C D : Formula m}
    (e : Proof Δ (.eq (S.form σ A) (T.form σ C)))
    (h : Proof Δ (.eq (S.form σ B) (T.form σ D))) :
    Proof Δ (.eq (S.form σ (.conj A B)) (T.form σ (.conj C D))) := by
  change Proof Δ (.eq (Assembly.conj (S.form σ A) (S.form σ B)) (Assembly.conj (T.form σ C) (T.form σ D)))
  exact pairMove 2 e h

def sameNot (σ : Slots n m) {A B : Formula m}
    (e : Proof Δ (.eq (S.form σ A) (T.form σ B))) :
    Proof Δ (.eq (S.form σ A.neg) (T.form σ B.neg)) := by
  change Proof Δ (.eq (arrow (S.form σ A) Assembly.bottom)
    (arrow (T.form σ B) Assembly.bottom))
  exact pairMove 3 e (.refl Assembly.bottom)

def restrictionEq (σ : Slots n m) (s : DirectFits S x g) (t : DirectFits T x g)
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.form σ (restrictionOf p x g)) (T.form σ (restrictionOf q x g))) :=
  by
    have cell := (S.staticForm (Δ := Δ) σ (shapeOfCell x g) s.cell).symmEq.eqTrans
      (T.staticForm σ (shapeOfCell x g) t.cell)
    have sub := (S.staticForm (Δ := Δ) σ (TreeScan.Travel.sub (TreeScan.argument x) g) s.subset).symmEq.eqTrans
      (T.staticForm σ (TreeScan.Travel.sub (TreeScan.argument x) g) t.subset)
    have child := provesEq (x := TreeScan.lhs x) (g := TreeScan.argument x) σ s.gate t.gate e
      s.tests.leftTerm t.tests.leftTerm s.argument t.argument
    have out := sameConj σ cell (sameConj σ sub child)
    exact out

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
