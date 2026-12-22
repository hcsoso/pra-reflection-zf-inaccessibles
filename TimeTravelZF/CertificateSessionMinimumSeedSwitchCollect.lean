import TimeTravelZF.CertificateSessionMinimumSeedSwitchLayer

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch



namespace Visible
open Arithmetic.Certificate
open Uniform.Fields.SeedScanner
open Scan Assembly
open Slot (compiled termPeak)
open Pattern (substNum substCons substExpr substArgs)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (HistoryRow pairMove)
open ScanTable.LaunchCode (mainCode auxCode)
open HistoryInduction (Language)
variable {L : Language} {Γ : List (Formula 2)}
variable {τ : Fin 6 → Term 2} {count e q w g i : Term 2}
set_option maxHeartbeats 125000

open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode (Batch Loop)
open MinimumFold.Pack.ContextCode.Loop (X I)
open Uniform (hypotheses)

/-- The physical inputs are packed into one free variable. This leaves
a second variable for the current entry of the specialization menu. -/
structure Layout where
  requirement : Formula 1
  w : Term 1
  g : Term 1
  count : Term 1
  form : Term 1
  reader : Term 1
  inputs : Fin 6 → Term 1

namespace Layout
variable (B : Layout) (space : width ≤ d) (r : Engines) (extra : Program 3)

def argsAt (z : Term n) (j : Fin 6) := (B.inputs j).subst (Loop.single z)
def formAt (z : Term n) := B.form.subst (Loop.single z)
def readerAt (z : Term n) := B.reader.subst (Loop.single z)

def loop : Loop where
  requirement := B.requirement
  width := B.w
  context := B.g
  count := B.count
  conclusion := stage (B.argsAt X) (wide space) r extra
    (B.count.subst (Loop.single X)) (B.formAt X) (B.readerAt X) I

theorem result (z i : Term n) :
    let P := B.loop space r extra
    P.result z i =
      stage (B.argsAt z) (wide space) r extra (P.limit z) (B.formAt z) (B.readerAt z) i := by
  simp only [Loop.result,loop,subStage,argsAt,formAt,readerAt,Specialize.termComp,Loop.oneSub,
    X,I,Term.subst,Loop.limit]
  rfl

def prepared :=
  let P := B.loop space r extra
  Ready [P.needs X] (P.size X) (P.env X) (B.readerAt X) (B.argsAt X)

def entries (L : Language) :=
  let P := B.loop space r extra
  HistoryRow L [lower (P.limit X) (.unary .succ I),P.needs X] (P.size X) (P.env X)
    (Visible.single (B.argsAt X) r (P.limit X) (B.formAt X) (B.readerAt X) I)

def start (data : B.prepared space r extra) :
    (B.loop space r extra).First L := by
  let P := B.loop space r extra
  unfold Loop.First
  rw [result]
  exact initial space r extra (P.limit X) (B.formAt X) data

def next (data : B.prepared space r extra) (leaf : B.entries space r extra L) :
    (B.loop space r extra).Later L := by
  let P := B.loop space r extra
  let H := lower (P.limit X) (.unary .succ I)
  have valid : Ready [H,P.needs X] (P.size X) (P.env X) (B.readerAt X) (B.argsAt X) :=
    ⟨PRA.under H data.env,PRA.under H data.reader,fun j => PRA.under H (data.inputs j)⟩
  unfold Loop.Later
  rw [result,result]
  exact (push (i := I) (count := P.limit X) (e := B.formAt X) space r extra valid).apply leaf

def output (z : Term n) :=
  let P := B.loop space r extra
  stage (B.argsAt z) (wide space) r extra (P.limit z) (B.formAt z) (B.readerAt z) (P.limit z)

def assemble (qf : QuantifierFree B.requirement) (data : B.prepared space r extra)
    (leaf : B.entries space r extra L) {z : Term n} (h : Proof Δ ((B.loop space r extra).needs z)) :
    let P := B.loop space r extra
    HistoryRow L Δ (P.size z) (P.env z) (B.output space r extra z) := by
  have done := Loop.finish (B.start space r extra data) (B.next space r extra data leaf) qf h
  rw [result] at done
  exact done

def family (qf : QuantifierFree B.requirement) (data : B.prepared space r extra)
    (leaf : B.entries space r extra L) {f G : Term 2 → Term 2} {W : Term 2} (expr : Expressible f)
    (h : ∀ x, Proof hypotheses ((B.loop space r extra).needs (f x)))
    (hw : ∀ x, Proof hypotheses (.eq ((B.loop space r extra).size (f x)) W))
    (hg : ∀ x, Proof hypotheses (.eq ((B.loop space r extra).env (f x)) (G x))) :
    Batch L W G (fun x => B.output space r extra (f x)) :=
  Loop.batch (B.start space r extra data) (B.next space r extra data leaf) qf expr h hw hg
    (fun x => by rw [result]; exact .refl _)

end Layout

end Visible

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
