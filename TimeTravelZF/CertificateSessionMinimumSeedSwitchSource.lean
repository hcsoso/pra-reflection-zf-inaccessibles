import TimeTravelZF.CertificateSessionMinimumSeedSwitchNormalize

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
set_option maxHeartbeats 115000

open Pattern (Slots)
open Template.Standard (Admissible)
variable {σ : Slots 2 n} {p : Program 2} {f : Program 3} {gate reply : Term 2}

open MinimumFold.Pack.ContextCode (Loop shrink)
open Uniform (hypotheses)
open PathFold.Packed
variable (space : width ≤ d) (r : Engines) (extra : Program 3)

structure Source where
  need : Formula 2
  w : Term 2
  g : Term 2
  count : Term 2
  form : Term 2
  reader : Term 2
  inputs : Fin 6 → Term 2

namespace Source
variable (B : Source)

def select (z : Term n) := Scan.slots (fst z) (snd z)
def collapse : Fin 2 → Term 1 := select (.var 0)
def packet : Term 2 := Travel.pair (.var 0) (.var 1)

def layout : Layout where
  requirement := B.need.subst collapse
  w := B.w.subst collapse
  g := B.g.subst collapse
  count := B.count.subst collapse
  form := B.form.subst collapse
  reader := B.reader.subst collapse
  inputs j := (B.inputs j).subst collapse

theorem project (z : Term n) :
    (fun i => (collapse i).subst (Loop.single z)) = select z := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
  · exact Term.subst_unary _ _ _
  · exact Term.subst_unary _ _ _

def recovered : Vector.Equal Γ (select packet) Term.var :=
  Fin.cases (pairFields.left _ _) (Fin.cases (pairFields.right _ _) (fun i => Fin.elim0 i))

def recover (t : Term 2) : Proof Γ (.eq (t.subst (select packet)) t) := by
  have p := recovered (Γ := Γ) |>.term t
  rw [Term.subst_var] at p
  exact p

def output := stage B.inputs (wide space) r extra B.count B.form B.reader B.count

theorem argList (z : Term n) :
    B.layout.argsAt z = fun j => (B.inputs j).subst (select z) := by
  funext j
  simp only [Layout.argsAt,layout,Specialize.termComp,project]

theorem atInput (z : Term n) :
    B.layout.output space r extra z = (B.output space r extra).subst (select z) := by
  simp only [Layout.output,argList,Layout.formAt,Layout.readerAt,Loop.limit,
    Layout.loop,output,subStage]
  simp only [layout,Specialize.termComp,project]

def transport {A : Formula 2} (h : Proof [B.need] A) :
    Proof [B.need.subst shrink] (A.subst shrink) :=
  (Specialize.closed shrink (show Proof [] (.imp B.need A) from .impIntro h)).impElim
    (.logical (.premise .zero))

def prepared (data : Ready [B.need] B.w B.g B.reader B.inputs) :
    B.layout.prepared space r extra := by
  simp only [Layout.prepared,Loop.needs,Loop.size,Loop.env,argList,Layout.readerAt,
    Layout.loop]
  simp only [layout,Specialize.formulaComp,Specialize.termComp,project]
  constructor
  · have a := B.transport data.env
    simp only [envOk,Formula.subst,Term.subst_binary,Term.subst_one] at a
    exact a
  · have a := B.transport data.reader
    simp only [symbolOk,Formula.subst,Term.subst_binary,Term.subst_one,Pattern.substNum] at a
    exact a
  · intro j
    have a := B.transport (data.inputs j)
    simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at a
    exact a

def leaves (L : Language) :=
  let i := Loop.I
  let m := B.count.subst shrink
  HistoryRow L [lower m (.unary .succ i),B.need.subst shrink] (B.w.subst shrink) (B.g.subst shrink)
    (single (fun j => (B.inputs j).subst shrink) r m (B.form.subst shrink) (B.reader.subst shrink) i)

def entries (leaf : B.leaves r L) : B.layout.entries space r extra L := by
  simp only [Layout.entries,Loop.needs,Loop.size,Loop.env,Loop.limit,argList,Layout.formAt,
    Layout.readerAt,Layout.loop]
  simp only [layout,Specialize.formulaComp,Specialize.termComp,project]
  exact leaf

def recoverProof {u : Term 2}
    (h : Proof Γ (.eq u (seq ((B.layout.loop space r extra).size packet)
      ((B.layout.loop space r extra).env packet) (B.layout.output space r extra packet)))) :
    Proof Γ (.eq u (seq B.w B.g (B.output space r extra))) := by
  rw [atInput] at h
  simp only [Loop.size,Loop.env,Layout.loop,layout,Specialize.termComp,project] at h
  exact h.eqTrans (mapTwo .nodeCode (recover B.w)
    (mapTwo .nodeCode (recover B.g) (recover (B.output space r extra))))

def assemble (qf : QuantifierFree B.need) (data : Ready [B.need] B.w B.g B.reader B.inputs)
    (leaf : B.leaves r L) (h : Proof Γ B.need) :
    HistoryRow L Γ B.w B.g (B.output space r extra) := by
  have needed : Proof Γ ((B.layout.loop space r extra).needs packet) := by
    simp only [Loop.needs,Layout.loop,layout,Specialize.formulaComp,project]
    exact recovered.symm.formula qf (by rw [Formula.subst_var]; exact h)
  let row := B.layout.assemble space r extra (Specialize.free collapse qf)
    (B.prepared space r extra data) (B.entries space r extra leaf) needed
  exact ⟨row.code,B.recoverProof space r extra row.check⟩

end Source

end Visible

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
