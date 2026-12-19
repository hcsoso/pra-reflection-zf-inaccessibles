import TimeTravelZF.BoundaryTIProvenanceRecall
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

def address (c : Term n) :=
  let pkt := fst (Cert.pointer c)
  Links.target (noteAt pkt) (refAt pkt)

def linked (u f z : Term n) :=
  Formula.conj (compatible f (sourceF z)) (agreement u (frameOf z) f (sourceF z))

def atDestination (call : Proof Δ (Tower.destination G u f x c)) :
    Proof Δ (.conj (mem G.log (address c)) (linked u f (address c))) := by
  have caller := Proof.conjLeft (Proof.conjLeft call)
  have ticket := Proof.conjLeft caller
  have ptr := Proof.conjLeft (Proof.conjRight ticket)
  have hit := Color.slotMem (Proof.conjLeft (Proof.conjRight ptr))
  have same := Proof.conjLeft (Proof.conjRight caller)
  have link := Proof.conjLeft (Proof.conjRight (Proof.conjRight caller))
  let pkt := fst (Cert.pointer c)
  have eq : Proof Δ (.eq (sourceF (address c)) (sourceF (refAt pkt))) :=
    Annotation.head (Annotation.tail (.refl (Links.target (noteAt pkt) (refAt pkt))))
  have frame := Proof.conjLeft (fieldsAt (Δ := Δ) (.refl (Links.target (noteAt pkt) (refAt pkt))))
  exact .conjIntro hit (.conjIntro (Links.join (Signature.reverse same) (Links.formulaEq eq.symmEq))
    (link.symmEq.eqTrans (mapTwo (Partial.Walk.run true) eq
      (mapOne .rightCode (mapOne bindings frame))).symmEq))

def returnTo (old : Proof Δ (intact test T G.log))
    (call : Proof Δ (Tower.destination G u f x c))
    (legacy : Proof (prior test (address c) :: Δ) R)
    (service : ∀ i A, Occurs T i A →
      Proof (Formula.conj (.eq (key (address c)) (.numeral (10+(i+1)))) (claim A (address c)) ::
        linked u f (address c) :: Δ) R) : Proof Δ R := by
  have point := atDestination call
  refine route old (.conjLeft point) legacy ?_
  intro i A pos
  have rule := Proof.impElim (.impIntro (.impIntro (service i A pos))) (Proof.conjRight point)
  exact .impElim (PRA.under _ rule) (.logical (.premise .zero))

end TimeTravelZF.Inaccessible.Induction.Provenance
