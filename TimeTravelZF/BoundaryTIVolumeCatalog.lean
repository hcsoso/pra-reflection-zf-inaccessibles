import TimeTravelZF.BoundaryTIVolumeCases
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric


variable (b : Book) {p : List Bool} {o m k : Nat} {Γ : Aux.Ctx} {A : Aux.F} {t : Aux.Num}

def requests := Unified.sites (start b).tree
def sites := requests b ++ Index.sites
def bodies := (requests b).map Prod.fst ++ Index.bodies
def numbers (k : Nat) := Menu.atSite (start b) ++ Index.numbers k

theorem minimum (h : Reach (start b) p ⟨.least A t,o,m,Γ⟩) :
    (A,t) ∈ sites b ∧ A ∈ bodies b := by
  have hit : (A,t) ∈ requests b := Unified.included h (by simp [Unified.sites])
  exact ⟨List.mem_append_left _ hit,
    List.mem_append_left _ (List.mem_map.mpr ⟨(A,t),hit,rfl⟩)⟩

theorem fixedMinimum {j : Index.Idx} (h : Reach (Index.start j) p ⟨.least A t,o,m,Γ⟩) :
    (A,t) ∈ sites b ∧ A ∈ bodies b :=
  ⟨List.mem_append_right _ (Index.minimum h).1,List.mem_append_right _ (Index.minimum h).2⟩

theorem numeric {z : Site} (h : Reach (start b) p z) : Menu.atSite z ⊆ numbers b k :=
  fun _ e => List.mem_append_left _ (Menu.included h e)

theorem fixedNumeric {z : Site} {j : Index.Idx} (h : Reach (Index.start j) p z) :
    Menu.atSite z ⊆ numbers b k :=
  fun _ e => List.mem_append_right _ (Index.numeric h e)

def gateWith (base : Program 1) := Minimum.Gate.chain base (bodies b)
def allows (base : Program 1) (mem : A ∈ bodies b) : Minimum.Build.Accepts (gateWith b base) A := by
  intro m Γ N d e w j log ann refs
  exact Minimum.Gate.pass mem base (Minimum.Gate.accepts A N d e w j log ann refs)

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
