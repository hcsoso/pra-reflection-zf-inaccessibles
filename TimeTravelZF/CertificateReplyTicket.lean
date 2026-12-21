import TimeTravelZF.CertificateReplyStable
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

namespace Runtime
variable {r : Slot n} {v j : Term n}

open PRA.Specialize
open Provenance (subRise)
variable {m : Nat} {h t : Term n}


set_option maxHeartbeats 1100000
def mapSlot (σ : Fin n → Term m) (r : Slot n) : Slot m :=
  ⟨r.value.subst σ,
   r.note.subst σ,
   r.ref.subst σ,
   r.images.subst σ,
   r.page.subst σ,
   r.level.subst σ,
   r.first.subst σ,
   r.second.subst σ,
   r.credit.subst σ,
   r.pastA.subst σ,
   r.pastB.subst σ⟩

def liftSlot (r : Slot n) : Slot (n+1) :=
  ⟨rise r.value,
   rise r.note,
   rise r.ref,
   rise r.images,
   rise r.page,
   rise r.level,
   rise r.first,
   rise r.second,
   rise r.credit,
   rise r.pastA,
   rise r.pastB⟩

def mapSite (σ : Fin n → Term m) (G : Site n) : Site m :=
  ⟨G.level,G.budget.subst σ,G.table.subst σ,G.pages.subst σ,G.board.subst σ,
    G.log.subst σ,G.bound.subst σ⟩

def ticket (G : Site n) (r : Slot n) (log v w f : Term n) :=
  Formula.conj (clean G f r.images w) (r.saved G log v w f)

theorem subTicket (σ : Fin n → Term m) (G : Site n) (r : Slot n) (log v w f : Term n) :
    (ticket G r log v w f).subst σ =
      ticket (mapSite σ G) (mapSlot σ r) (log.subst σ) (v.subst σ) (w.subst σ) (f.subst σ) := by
  unfold ticket clean Slot.saved
  simp only [mapSite,mapSlot]
  subst_formulas ObjectWalk.Joint.valid ByTable.holds Nested.evidence Travel.size Env.obj Env.nums snapshot

theorem liftTicket (G : Site n) (r : Slot n) (log v w f : Term n) :
    (ticket G r log v w f).weaken =
      ticket (Provenance.raised G) (liftSlot r) (rise log) (rise v) (rise w) (rise f) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((_ : Formula n).rename _), Formula.subst_rename,subTicket]
  simp only [mapSite,mapSlot,Provenance.raised,liftSlot,rise,← Term.subst_rename,Term.subst_var]

theorem pointerRise (r : Slot n) : rise r.pointer = (liftSlot r).pointer := by
  simp only [Slot.pointer,Loaded.pointer,liftSlot,rise,Travel.pair,Track.Batch.packet,
    Nested.record,Term.rename_binary]

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge