import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationPayload
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeBasic
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeArithmetic
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeClose
import TimeTravelZF.CertificateSessionMinimumSeedDepthCompile

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 1600000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
variable {k : Nat} {p : Program 2} {leaf : Program 3}

open Lowering
open TreeScan.Library.Encode (val)
open Source.Quote (num form)
open TimeTravelZF.Inaccessible.Induction.Transfer
open ScanTable.FixedLookup.NumberGate (args)
namespace NumberSite

open Arithmetic.Certificate
open Migration
namespace Fabric
variable {x y z c h r l o w : Term n}
set_option maxHeartbeats 600000

open DynamicSite (headAt body subtree)
open Migration.Clause (useClause)
variable {N p₀ b₀ log labels tape : Term n}
variable {σ : Fin 7 → Term n}
set_option linter.unusedSimpArgs false

open Pattern (Slots)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Switch
open DynamicSite (model)
open Template (HistoryRow)
open Scan Assembly
variable {S T : Slot 2} {s t : DynamicSite}
variable {L : HistoryInduction.Language} {Γ : List (Formula 2)} {W G : Term 2}
variable {p q : Triple 2} {gt : 3 < d}
namespace Step
namespace Fold


open PathFold.Packed
def outputMove {a b u v : Triple n} (d : Nat) (s : DynamicSite)
    (l : Proof Δ (same a u)) (r : Proof Δ (same b v)) :
    Proof Δ (same (Triple.output (a.symbols d b) s) (Triple.output (u.symbols d v) s)) :=
  let e := agrees d l r
  .conjIntro (e.heads _) (.conjIntro (e.heads _) (e.heads _))

def packet (p q : Triple 2) (d : Nat) (s : DynamicSite) (a : Term 2)
    (ρ : Fin 2 → Term n) {l r : Triple n}
    (left : Proof Δ (same (castTriple p ρ) l)) (right : Proof Δ (same (castTriple q ρ) r)) :
    let out := pack (Triple.output (p.symbols d q) s) a
    Proof Δ (same (data (out.subst ρ)) (Triple.output (l.symbols d r) s)) := by
  let u := Triple.output (p.symbols d q) s
  have h : Proof Δ (same (castTriple u ρ) (Triple.output (l.symbols d r) s)) := by
    simp only [u,castTriple,Triple.output,Rename.subCode,subSymbols]
    exact outputMove d s left right
  dsimp only
  simp only [pack,Travel.pair,Term.subst_binary]
  exact trans (unpack (castTriple u ρ) _) h

def unaryOut {j : Nat} (s : DynamicSite)
    (h : Done k gt L [before k gt L j widthAt envAt operand,envOk widthAt envAt]
      widthAt envAt (Triple.output ((data operand).symbols d (data operand)) s))
    (w g : Term n) {r : Triple n} (e : Proof Δ (same (data x) r)) :
    Proof Δ (same (data ((Rule.make h).run w g x)) (Triple.output (r.symbols d r) s)) := by
  have a : Proof Δ (same (castTriple (data operand) (slotsAt w g x)) r) := by
    rw [atChild]
    exact e
  exact packet _ _ d s h.row.code _ a a

def binaryOut {j : Nat} (s : DynamicSite)
    (h : Done k gt L [before k gt L j widthAt envAt operand,envOk widthAt envAt]
      widthAt envAt (Triple.output ((data (fst operand)).symbols d (data (snd operand))) s))
    (w g x y : Term n) :
    Proof Δ (same (data ((Rule.make h).run w g (Travel.pair x y)))
      (Triple.output ((data x).symbols d (data y)) s)) := by
  let ρ := slotsAt w g (Travel.pair x y)
  have a : Proof Δ (same (castTriple (data (fst operand)) ρ) (data x)) := by
    rw [atLeft]
    exact liftEq (pairFields.left _ _)
  have b : Proof Δ (same (castTriple (data (snd operand)) ρ) (data y)) := by
    rw [atRight]
    exact liftEq (pairFields.right _ _)
  exact packet _ _ d s h.row.code _ a b

variable (space : Space k d) (gt : 3 < d) (L : HistoryInduction.Language)

def basicOut (w g : Term n) {r : Triple n} (e : Proof Δ (same (data x) r))
    (j : Nat) (lt : j < 5) :
    let s := model gt
    Proof Δ (same (data ((algebra space gt L j (by omega)).run w g x))
      (Triple.output (r.symbols d r) (atom j s.principal s.principal))) := by
  match j with
  | 0 => unfold algebra basic; exact unaryOut _ _ w g e
  | 1 => unfold algebra basic; exact unaryOut _ _ w g e
  | 2 => unfold algebra basic; exact unaryOut _ _ w g e
  | 3 => unfold algebra basic; exact unaryOut _ _ w g e
  | 4 => unfold algebra basic; exact unaryOut _ _ w g e
  | _+5 => omega

def recordOut (w g : Term n) {r : Triple n} (e : Proof Δ (same (data x) r)) :
    let s := model gt
    Proof Δ (same (data ((algebra space gt L 5 (by decide)).run w g x))
      (Triple.output (r.symbols d r) (record s.principal s.subject s.proof))) := by
  unfold algebra basic
  exact unaryOut _ _ w g e

def relationOut (w g : Term n) {r : Triple n} (e : Proof Δ (same (data x) r))
    (j : Nat) (ok : j = 6 ∨ j = 7) :
    let s := model gt
    Proof Δ (same (data ((algebra space gt L j (by omega)).run w g x))
      (Triple.output (r.symbols d r) (atom j s.principal s.subject))) := by
  by_cases a : j = 6
  · subst j; unfold algebra basic; exact unaryOut _ _ w g e
  · have b := ok.resolve_left a
    subst j; unfold algebra basic; exact unaryOut _ _ w g e

def singleOut (w g x : Term n) (j : Nat) (ok : j = 8 ∨ j = 10 ∨ j = 11) :
    Proof Δ (same (data ((algebra space gt L j (by omega)).run w g x))
      (Triple.output ((data x).symbols d (data x)) (single j (model gt)))) := by
  have e : Proof Δ (same (data x) (data x)) := liftEq (.refl x)
  by_cases a : j = 8
  · subst j; unfold algebra branch; exact unaryOut _ _ w g e
  by_cases b : j = 10
  · subst j; unfold algebra branch; exact unaryOut _ _ w g e
  have c : j = 11 := by omega
  subst j; unfold algebra branch; exact unaryOut _ _ w g e

def joinOut (w g x y : Term n) :
    let s := second (d := d) (space (data operand) (data operand)).large
    Proof Δ (same (data ((algebra space gt L 9 (by decide)).run w g (Travel.pair x y)))
      (Triple.output ((data x).symbols d (data y)) (both (model gt) s))) := by
  unfold algebra join
  exact binaryOut _ _ w g x y
end Fold
end Step
end Fabric
end NumberSite

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
