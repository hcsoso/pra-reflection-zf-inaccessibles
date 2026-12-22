import TimeTravelZF.CertificateSessionMinimumSeedSwitchVisible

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
set_option maxHeartbeats 950000

def width := max capacity.width Code.capacity.width

theorem wide (h : width ≤ d) : 3 < d :=
  (capacity.fits (⟨d,fun _ => .zero,fun _ => .zero⟩ : Slot 2) (Nat.max_le.mp h).1).menu.wide

structure Ready (Γ : List (Formula 2)) (w g q : Term 2) (τ : Fin 6 → Term 2) where
  env : Proof Γ (envOk w g)
  reader : Proof Γ (symbolOk (.numeral 3) q)
  inputs : ∀ j, Proof Γ (expression w (τ j))

variable (space : width ≤ d) (r : Engines) (extra : Program 3)

def aux (h : width ≤ d) (j : Fin 5) : Program 3 :=
  let S : Slot 2 := ⟨d,fun _ => .zero,fun _ => .zero⟩
  have huge : 11 < d := (capacity.fits S (Nat.max_le.mp h).1).code.large
  S.auxiliary ⟨j.val,Nat.lt_trans j.isLt (Nat.lt_trans (by decide : 5 < 11) huge)⟩

def initial (count e : Term 2) (data : Ready Γ w g q τ) :
    HistoryRow L Γ w g (stage τ (wide space) r extra count e q .zero) := by
  let w₀ := Term.numeral (n := 2) (program extra)
  let S : Slot 2 := ⟨d,fun | 0 => q | _+1 => w₀,fun _ => .zero⟩
  have valid : S.Good Γ
    | 0 => data.reader
    | _+1 => fixedSymbol extra
  let room := capacity.fits S (Nat.max_le.mp space).1
  let f := aux space 0
  let law := Switch.base (Δ := []) room.menu.wide call (Slot.marker d) f (.zero 3)
  let row := (law.run valid (directValid data.inputs) (ClaimCode.Path.fromEnv data.env)).history L
  have h : compiled S Γ w₀ f := auxCode S ⟨0,Nat.lt_trans (by decide : 0 < 3) (wide space)⟩
  have h₀ : compiled S Γ (r.value extra .zero count e) f :=
    (r.zeroEq extra count e).eqTrans h
  have u : compiled S Γ (Respond.value (wide space) r .zero count e q) (.zero 3) :=
    (Respond.zeroEq (wide space) r count e q).eqTrans (.refl _)
  exact row.cast (agree room (Code.activeCode room.code (mainCode S) h h₀) u).symmEq

def channels (d : Nat) (q top item prev leaf tail : Term 2) : Slot 2 :=
  ⟨d,fun
    | 0 => q
    | 1 => top
    | 2 => item
    | 3 => prev
    | 4 => leaf
    | _+5 => tail,
    fun _ => .zero⟩

def push (data : Ready Γ w g q τ) :
    HistoryRow L Γ w g
      (arrow (single τ r count e q i)
        (arrow (stage τ (wide space) r extra count e q i)
          (stage τ (wide space) r extra count e q (.unary .succ i)))) := by
  let top := Term.numeral (n := 2) (program extra)
  let entry := r.item count e i
  let prev := r.value extra i count e
  let leaf := Respond.single r count e i
  let rest := Respond.value (wide space) r i count e q
  let S := channels d q top entry prev leaf rest
  have valid : S.Good Γ
    | 0 => data.reader
    | 1 => fixedSymbol extra
    | 2 => RootCode.guardThreeOk _
    | 3 => r.valid extra i count e
    | 4 => RootCode.guardThreeOk _
    | _+5 => Respond.valid (wide space) r i count e data.reader
  let room := capacity.fits S (Nat.max_le.mp space).1
  let F := aux space
  let law := Switch.step (Δ := []) room.menu call (Slot.marker d) (F 0) (F 1) (F 2) (F 3) (F 4)
  let row := (law.run valid (directValid data.inputs) (ClaimCode.Path.fromEnv data.env)).history L
  have wire (j : Fin 5) : compiled S Γ (S.symbols (j.val+1)) (F j) :=
    auxCode S ⟨j.val,Nat.lt_trans j.isLt (Nat.lt_trans (by decide : 5 < 11) room.code.large)⟩
  have hq : compiled S Γ q (Slot.marker d) := mainCode S
  have ht : compiled S Γ top (F 0) := wire 0
  have he : compiled S Γ entry (F 1) := wire 1
  have hp : compiled S Γ prev (F 2) := wire 2
  have hf : compiled S Γ leaf (F 3) := wire 3
  have hr : compiled S Γ rest (F 4) := wire 4
  have hh : compiled S Γ (r.value extra (.unary .succ i) count e) (eitherP (F 1) (F 2)) :=
    (r.nextEq extra i count e).eqTrans (ScanTable.LaunchCode.either room.code.scan he hp)
  have hy : compiled S Γ (Respond.value (wide space) r (.unary .succ i) count e q)
      (choose (Slot.marker d) (F 1) (F 3) (F 4)) :=
    (Respond.next (wide space) r (Nat.max_le.mp space).2 i count e q).eqTrans
      (Code.selectedCode room.code hq he hf hr)
  have a := agree (τ := τ) room (Code.keyCode room.code hq he) hf
  have b := agree (τ := τ) room (Code.activeCode room.code hq ht hp) hr
  have c := agree (τ := τ) room (Code.activeCode room.code hq ht hh) hy
  exact row.cast (Template.pairMove 3 a (Template.pairMove 3 b c)).symmEq

end Visible

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
