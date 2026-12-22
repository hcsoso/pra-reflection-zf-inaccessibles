import TimeTravelZF.CertificateSessionMinimumSeedLayout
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



open Template.Bundle (Family front shifted)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock)
variable {n : Nat} {S : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {τ : Slots 2 n}

def bridge (gt : 3 < S.arity) (τ : Slots 2 n) (x y : Term n) :
    Proof Δ (.eq (S.form τ (.eq (.binary Inaccessible.proper x y) .one))
      (rel Inaccessible.proper (S.expr (τ 0) x) (S.expr (τ 0) y))) := by
  let f : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  let B : Formula 2 := .eq (.binary Inaccessible.proper (.var 0) (.var 1)) .one
  have small : Slot.formulaPeak B < 4 := by decide
  have e := (S.staticForm (Δ := Δ) (S.plug τ f) B (Nat.lt_of_lt_of_le small gt)).symmEq
  rw [S.plugForm] at e
  exact e

def successor (D : Dynamic.Session) (p x t c : Term n) :=
  let cfg := History.header (Dynamic.startInput D.fuel D.k p)
  (nextRow D.k cfg (D.row x t) c).tape

def advances (D : Dynamic.Session) (p b x y t prev c : Term n) (gt : 3 < S.arity) :
    Procedure S [D.certified p b x y t prev]
      (.eq (.binary Inaccessible.proper prev (successor D p x t c)) .one) := by
  let A := D.certified p b x y t prev
  have r : Procedure S [A] A := .logical (.premise .zero)
  let cfg := History.header (Dynamic.startInput D.fuel D.k p)
  exact (Distance.afterReturn gt D.k cfg (D.row x t) c prev (clock t)).impElim
    r.conjLeft.conjLeft.conjRight.conjLeft

def successorRow (D : Dynamic.Session) (p b x y t prev c : Term n)
    (gt : 3 < S.arity) (ok : S.Good Δ) (v : Admissible Δ τ w) (G : Template.Ambient Δ w)
    (q : Fin 4 → Term 2) (align : Proof Δ (.eq (S.expr (τ 0) prev) (q 0))) :
    let A := S.form τ (D.certified p b x y t prev)
    let u := S.expr (τ 0) (successor D p x t c)
    Template.Row Δ w (cons A (G.tail 0))
      ((Family.plain (Δ := Δ) (Family.transition D.k)).atArgs (Template.Bundle.front u q)) := by
  have r := (advances D p b x y t prev c gt).run ok v G
  exact Template.Row.cast r ((bridge gt τ prev _).eqTrans
    (relMove Inaccessible.proper align (.refl _)))

def alignment {ρ : Slots 2 4} (v : Admissible Δ ρ w) (i : Fin 4) :
    Proof Δ (.eq (ρ 1 i) (shifted (ρ 0) i)) :=
  ((Walk.Action.shiftTerm .zero _).eqTrans (v.stable.shift 0 0 (by decide) i)).symmEq

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
