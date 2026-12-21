import TimeTravelZF.CertificateExitAnswer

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
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}


open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Agreement ProofTree.Depth
open Track.Batch (noteAt refAt)
open Mode.Screen
open Frozen (late signs)
open Script.Scan
open Answers
open History (numberSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable {p base prev z : Term n} {raw adm : Program 1}

open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {k : Nat} {g : Term n}

def searchLaw (g z : Term n) :=
  Formula.imp (Travel.mem g z) (.conj (Inputs.inRange g (Exit.pos g z)) (Reindex.found g z))

def searchSchema : Formula 2 := searchLaw (.var 0) (.var 1)

def searchProof : Proof [] searchSchema := by
  refine .impIntro ?_
  have h := Reindex.search (Δ := [Travel.mem (.var (n := 2) 0) (.var 1)])
    (g := .var 0) (a := .var 1) (.logical (.premise .zero))
  exact .conjIntro (Grid.inside h) h

def searchLog (bound : Slot.formulaPeak searchSchema < slot.arity)
    (h : Procedure slot Δ (Travel.mem g z)) :
    Procedure slot Δ (.conj (Inputs.inRange g (Exit.pos g z)) (Reindex.found g z)) := by
  let σ : Fin 2 → Term n := Fin.cases g (Fin.cases z Fin.elim0)
  have law := Procedure.fixed (Γ := Δ) (slot := slot) σ searchProof bound
  simp only [searchSchema,searchLaw,Travel.mem,Inputs.inRange,Travel.size,Internal.lower,
    Reindex.found,Travel.slot,Exit.pos,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst,σ,Fin.cases_zero] at law
  exact law.impElim h

def pullEntry (room : SeedRoom k slot) (bound : Slot.formulaPeak searchSchema < slot.arity)
    (mask : Procedure slot Δ (Frozen.filteredAt base g))
    (sites : Procedure slot Δ (oldSites (Mode.Screen.site k raw adm) g))
    (hit : Procedure slot Δ (Travel.mem g z))
    (miss : Procedure slot Δ (prior (Mode.Screen.ordinary k raw) z).neg) :
    Procedure slot Δ (Travel.mem base z) := by
  have found := searchLog bound hit
  let i := Exit.pos g z
  have saved := Entries.Variable.readSlot room (oldTest (Mode.Screen.site k raw adm)) g .zero i z
    sites found.conjLeft found.conjRight
  have checked := Entries.Variable.readSlot room Frozen.filterCode g base i z
    mask found.conjLeft found.conjRight
  exact Mode.Screen.location room.wide k raw adm z base saved miss (readGuard room.wide z base checked)

def returnsTo (q : Program 1) (base g : Term n) :=
  Formula.all (.imp (Travel.mem (rise g) (.var 0))
    (.imp (prior q (.var 0)).neg (Travel.mem (rise base) (.var 0))))

def pullLog (room : SeedRoom k slot) (bound : Slot.formulaPeak searchSchema < slot.arity)
    (raw adm : Program 1) (base g : Term n) :
    Procedure slot Δ (.imp (Frozen.filteredAt base g)
      (.imp (oldSites (Mode.Screen.site k raw adm) g)
        (returnsTo (Mode.Screen.ordinary k raw) base g))) := by
  refine .impIntro (.impIntro (.allIntro (.impIntro (.impIntro ?_))))
  refine pullEntry (raw := raw) (g := rise g) (adm := adm) (z := .var 0) room bound ?_ ?_ ?_ ?_
  · have e : (Frozen.filteredAt base g).weaken = Frozen.filteredAt (rise base) (rise g) := by
      simp only [Frozen.filteredAt,Entries.allAt,Inputs.passes,Inputs.bad,Travel.size,Travel.pair,
        Formula.weaken,Formula.rename,Term.rename_binary,Term.rename_unary,Term.rename_zero,rise]
    rw [← e]
    exact .logical (.premise (.succ (.succ (.succ .zero))))
  · have e : (oldSites (Mode.Screen.site k raw adm) g).weaken =
        oldSites (Mode.Screen.site k raw adm) (rise g) := by
      simp only [oldSites,Entries.allAt,Inputs.passes,Inputs.bad,Travel.size,Travel.pair,
        Formula.weaken,Formula.rename,Term.rename_binary,Term.rename_unary,Term.rename_zero,rise]
    rw [← e]
    exact .logical (.premise (.succ (.succ .zero)))
  · exact .logical (.premise (.succ .zero))
  · exact .logical (.premise .zero)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded