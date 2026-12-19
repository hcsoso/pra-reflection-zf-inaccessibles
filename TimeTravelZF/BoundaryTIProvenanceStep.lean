import TimeTravelZF.BoundaryTIProvenancePhysical
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve

def successors (Δ : List (Formula n)) (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (src : Row n) (tab g labels : Term n) (R : Formula n) :=
  let G := landing k cfg src tab g
  let D := issuedPair k cfg src
  Responses (((changed k cfg src :: Δ).map Formula.weaken).map Formula.weaken)
    test T (raised (raised G)) (nextPair (nextPair D)) (twice g) (twice labels) R.weaken.weaken

def afterDraw {labels : Term n}
    (h : Proof Δ (stage test T k cfg src tab g u f x c a l))
    (deep : Proof Δ (Deep.ok l))
    (miss : Proof Δ (prior test (address c)).neg)
    (run : successors Δ test T k cfg src tab g labels R) :
    Proof Δ R := by
  have facts := Proof.conjRight h
  have arg := Proof.conjRight facts
  refine .impElim (.impIntro ?_) (Proof.conjLeft h)
  refine respond (G := landing k cfg src tab g) (D := issuedPair k cfg src)
    (test := test) (T := T) (g := g) (labels := labels) (u := u) (f := f) (x := x)
    (c := c) (a := a) (b := l) (PRA.under _ (.conjLeft facts))
    (PRA.under _ (.conjLeft arg)) (PRA.under _ (.conjRight arg)) (PRA.under _ deep) ?_ run
  exact .absurd (.impElim (PRA.under _ (PRA.under _ miss)) (.logical (.premise .zero)))

/-- One charged Draw supplies exactly two new dots. Every numerical
request uses this same pair. The successor handler receives both the
proper legal history and a certified argument at its actual destination. -/
def step {labels : Term n}
    (old : Proof Δ (History.ready k cfg src))
    (credit : Proof Δ (nonzeroTerm (Frame.fuel src.board)))
    (pin : Proof Δ (.eq (pointer src.board) .zero))
    (wide : Proof Δ (Internal.lower (width k src.board) .one))
    (budget : Proof Δ (Internal.lower cfg.budget (.numeral (Tower.grade T+2))))
    (savedRows : Proof Δ (intact test T g))
    (args : Proof Δ (moving k cfg.budget tab src.log src.board g u f x c a l))
    (deep : Proof Δ (Deep.ok l))
    (miss : Proof Δ (prior test (address c)).neg)
    (run : successors Δ test T k cfg src tab g labels R) :
    Proof Δ R :=
  afterDraw (launch old credit pin wide budget savedRows args) deep miss run

end TimeTravelZF.Inaccessible.Induction.Provenance
