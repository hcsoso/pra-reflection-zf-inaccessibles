import TimeTravelZF.CertificateSessionMinimumSeedEntry
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)



open Dynamic.Session
open Dynamic.Session.Seed (ordinary routeSchema)

namespace SeedInput


open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (Journal.blanks)
open TreeScan.Travel.Reindex (emptyFrame)

variable {n m : Nat} {Δ : List (Formula n)} {w : Term n}
def prepend (u : Nat → Term n) (τ : Slots n m) : Slots n (m+1) :=
  fun d => Fin.cases (u d) (τ d)

def prependOk {τ : Slots n m} {ρ : Slots n 4} (h : Admissible Δ ρ w)
    (i : Fin 4) (v : Admissible Δ τ w) :
    Admissible Δ (prepend (fun d => ρ d i) τ) w where
  valid d := Fin.cases (h.valid d i) (v.valid d)
  stable := {
    shift := fun d j le => Fin.cases (h.stable.shift d j le i) (v.stable.shift d j le)
    subst := fun d j le => Fin.cases (h.stable.subst d j le i) (v.stable.subst d j le) }

/-- Four launch arguments followed by the root tree, log, context,
    two lists of references and the shelf. -/
def join (ρ : Slots n 4) (τ : Slots n 6) : Slots n 10 :=
  prepend (fun d => ρ d 0) (prepend (fun d => ρ d 1)
    (prepend (fun d => ρ d 2) (prepend (fun d => ρ d 3) τ)))

def joinOk {ρ : Slots n 4} {τ : Slots n 6} (h : Admissible Δ ρ w)
    (v : Admissible Δ τ w) : Admissible Δ (join ρ τ) w :=
  prependOk h 0 (prependOk h 1 (prependOk h 2 (prependOk h 3 v)))

def layout (k : Nat) (i : Fin 29) : Term 10 :=
  let g := Launch.root k (.var (n := 10) 2) (.var 1)
  let r := Mixed.now k (.zero 3) g .zero
  let c := History.header g
  [r.log,r.board,r.key,r.marker,r.amount,r.first,r.second,r.domain,r.graph,r.grade,
   .var 5,.zero,.var 4,emptyFrame,.var 6,.var 7,.var 8,Labels.initial k (.zero 3) g,
   Journal.blanks,.var 9,.var 1,c.budget,c.archive,c.base,c.height,c.domain,c.graph,.var 3,.var 0].getD i.val .zero

def slots (ρ : Slots n 4) (τ : Slots n 6) := Pattern.plug (join ρ τ) (layout k)

def accepts {ρ : Slots n 4} {τ : Slots n 6} (h : Admissible Δ ρ w)
    (v : Admissible Δ τ w) : Admissible Δ (slots k ρ τ) w :=
  (joinOk h v).plug (layout k)

theorem aligned (ρ : Slots n 4) (τ : Slots n 6) (d : Nat) :
    slots k ρ τ d 28 = ρ d 0 ∧ slots k ρ τ d 20 = ρ d 1 ∧ slots k ρ τ d 27 = ρ d 3 :=
  ⟨rfl,rfl,rfl⟩

end SeedInput

def launchSlots (τ : Slots 2 6) := SeedInput.slots k (z.startSlots k) τ
def launchValid {τ : Slots 2 6} (v : Admissible hypotheses τ width) :
    Admissible hypotheses (z.launchSlots k τ) width :=
  SeedInput.accepts k (z.startValid k) v

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
