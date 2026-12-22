import TimeTravelZF.CertificateSessionMinimumSeedSwitchGenerator
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop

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
variable {S : Slot n} {x y z s : Term n} {p : Program 2} {r : Program 3}
variable {m : Nat} (τ : Fin 6 → Term n)

def call : Call 6 := ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5⟩

def statement (gate reply : Term n) : Term n :=
  let args := Pattern.args (fun i => Pattern.expr τ (call.inputs i))
  let ret := equals (τ 5) (appCode (.numeral 3) reply args)
  let fired := equals (appCode .one (Code.gateAt gate) (cons (τ 0) .zero))
    (Pattern.expr τ (.one (n := 6)))
  arrow ret (arrow fired bottom)

def single (r : Engines) (count form q i : Term n) :=
  statement τ (Code.keyAt q (r.item count form i)) (Respond.single r count form i)

def stage (gt : 3 < d) (r : Engines) (extra : Program 3) (count form q i : Term n) :=
  statement τ (Code.activeAt q (.numeral (program extra)) (r.value extra i count form))
    (Respond.value gt r i count form q)

structure Room (S : Slot 2) : Prop where
  code : Code.Room S
  args : Slot.maximum (fun i => termPeak (call.inputs i)) < S.arity
  one : termPeak (.one (n := 6)) < S.arity
  menu : MenuRoom S

def capacity : Capacity Room := by derive_capacity

def agree {τ : Fin 6 → Term 2} {gate reply : Term 2} {Γ : List (Formula 2)}
    (room : Room slot) (a : compiled slot Γ gate p) (b : compiled slot Γ reply r) :
    Proof Γ (.eq (statement τ gate reply)
      (slot.form (direct τ) (call.rejects p r))) := by
  have v := Slot.compiled.application (σ := τ) (v := call.inputs) b
    (fun i => slot.staticTerm τ _ (Nat.lt_of_le_of_lt (Slot.below (fun j => termPeak (call.inputs j)) i) room.args))
  have u := Slot.compiled.application (σ := τ) (v := fun _ => call.u)
    (Code.gateCode room.code a) (fun _ => Proof.refl _)
  exact Template.pairMove 3 (Template.pairMove 1 (.refl _) v) (Template.pairMove 3
    (Template.pairMove 1 u (slot.staticTerm τ .one room.one)) (.refl _))

theorem subKey (σ : Fin n → Term m) :
    (Code.keyAt s x).subst σ = Code.keyAt (s.subst σ) (x.subst σ) := by
  simp only [Code.keyAt,MenuGate.both,MenuGate.equal,GateCode.select,GateCode.less,
    GateCode.threeArgs,GateCode.app,PathCode.unary,ScannerCode.fixedP,ScannerCode.scan,
    ScannerCode.recurse,ScannerCode.pass,ScannerCode.node,PathCode.binary,PathCode.branch,substCons,substNum]

theorem subActive (σ : Fin n → Term m) :
    (Code.activeAt s x y).subst σ = Code.activeAt (s.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [Code.activeAt,MenuGate.both,GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,
    ScannerCode.fixedP,substCons,substNum,subKey]

theorem subStatement (σ : Fin n → Term m) :
    (statement τ x y).subst σ =
      statement (fun j => (τ j).subst σ) (x.subst σ) (y.subst σ) := by
  simp only [statement,arrow,equals,bottom,appCode,Code.gateAt,PathCode.binary,ScannerCode.fixedP,
    GateCode.app,substArgs,substExpr,substCons,substNum,Term.subst_one,Term.subst_zero]

theorem subStage (gt : 3 < d) (r : Engines) (extra : Program 3) (σ : Fin n → Term m) :
    (stage τ gt r extra s x y z).subst σ =
      stage (fun j => (τ j).subst σ) gt r extra (s.subst σ) (x.subst σ) (y.subst σ) (z.subst σ) := by
  simp only [stage,subStatement,subActive,Engines.value,Respond.subValue,Term.subst_ternary,substNum]

end Visible

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
