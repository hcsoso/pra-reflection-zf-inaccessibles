import TimeTravelZF.BoundaryTITransferScan
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Index
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric

variable {j : Idx} {p : List Bool} {o m k : Nat} {Γ : Aux.Ctx} {A : Aux.F} {t : Aux.Num}

def collect {α : Type} (f : Site → List α) :=
  (List.finRange transferBooks.length).flatMap fun j => f (start j)

theorem collected {α : Type} (f : Site → List α) (j : Idx) :
    f (start j) ⊆ collect f :=
  fun _ h => List.mem_flatMap.mpr ⟨j,by simp,h⟩

def requests := collect (fun z => Unified.sites z.tree)

def sites := requests ++ Unified.catalog
def bodies := requests.map Prod.fst ++ Minimum.Gate.catalog
def numbers (k : Nat) := collect Menu.atSite ++ Menu.catalogue k

theorem request (h : Reach (start j) p ⟨.least A t,o,m,Γ⟩) : (A,t) ∈ requests :=
  collected (fun z => Unified.sites z.tree) j (Unified.included h (by simp [Unified.sites]))

theorem minimum (h : Reach (start j) p ⟨.least A t,o,m,Γ⟩) :
    (A,t) ∈ sites ∧ A ∈ bodies :=
  ⟨List.mem_append_left _ (request h),
    List.mem_append_left _ (List.mem_map.mpr ⟨(A,t),request h,rfl⟩)⟩

theorem numeric {z : Site} (h : Reach (start j) p z) : Menu.atSite z ⊆ numbers k :=
  fun _ e => List.mem_append_left _ (collected Menu.atSite j (Menu.included h e))

theorem witness {u : Tree} (h : Reach (start j) p ⟨.witnessN A u,o,m,Γ⟩) :
    Menu.Key.bind Γ A ∈ numbers k := numeric h (List.mem_cons_self ..)

theorem application {u : Tree} (h : Reach (start j) p ⟨.instanceN A t u,o,m,Γ⟩) :
    Menu.Key.applyAt A t ∈ numbers k := numeric h (List.mem_cons_self ..)

def gateWith (base : Program 1) := Minimum.Gate.chain base bodies

def allows (base : Program 1) (mem : A ∈ bodies) : Minimum.Build.Accepts (gateWith base) A := by
  intro m Γ N b d w j log ann refs
  exact Minimum.Gate.pass mem base (Minimum.Gate.accepts A N b d w j log ann refs)

def allowsOld (base : Program 1) (mem : A ∈ Minimum.Gate.catalog) :
    Minimum.Build.Accepts (gateWith base) A :=
  allows base (List.mem_append_right _ mem)

def allowsNew (base : Program 1) (h : Reach (start j) p ⟨.least A t,o,m,Γ⟩) :
    Minimum.Build.Accepts (gateWith base) A :=
  allows base (minimum h).2

end TimeTravelZF.Inaccessible.Induction.Transfer.Index
