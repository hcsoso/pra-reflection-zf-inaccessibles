import TimeTravelZF.CertificateSessionMinimumSeedSwitchMount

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




namespace Mount
open Arithmetic.Certificate
open Uniform.Fields.SeedScanner
open Scan Assembly
open Slot (compiled peak)
open Pattern (Slots substNum substCons substExpr substArgs)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (HistoryRow)
open HistoryInduction (Language)
open MinimumFold.Pack
open MinimumFold.Pack.ContextCode (Loop shrink Batch)
open Uniform (hypotheses)
open PathFold.Packed
open Inaccessible.Induction.Transfer
variable {L : Language} {Γ : List (Formula 2)} {w q m e : Term 2}
variable (U : Slot 3) (space : Visible.width ≤ U.arity) (r : Engines) (k : Nat) (u : Term 2)
open MinimumFold.Pack.ContextCode.Vary (inputs guarded)
set_option maxHeartbeats 350000

theorem lifted (t : Term 2) : ((MinimumFold.Pack.lift t).subst inputs) = t.subst shrink := by
  rw [MinimumFold.Pack.lift,Specialize.termComp]
  apply congrArg (fun σ => t.subst σ)
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

def bank := guarded (template space r k u U)

def putCode (h : 11 < U.arity) (j : Fin 3) (t : Term 2)
    (atSlot : (template space r k u U).symbols (9+j.val+1) = MinimumFold.Pack.lift t)
    (ok : Proof Γ (symbolOk (.numeral 3) (t.subst shrink))) :
    compiled (bank U space r k u) Γ (t.subst shrink) (marker space j) := by
  let S := bank U space r k u
  let i : Fin S.arity := ⟨9+j.val,by change 9+j.val < U.arity; omega⟩
  have a := ScanTable.LaunchCode.auxCode (Γ := Γ) S i
  change Proof Γ (.eq (RootCode.guardThree
    (((template space r k u U).symbols (9+j.val+1)).subst inputs)) _) at a
  rw [atSlot,lifted] at a
  exact (RootCode.yes _ _ ok).symmEq.eqTrans a

def shrinkOk {t : Term 2} (h : Proof [] (symbolOk (.numeral 3) t)) :
    Proof Γ (symbolOk (.numeral 3) (t.subst shrink)) := by
  have a := Specialize.closed (Δ := Γ) shrink h
  simp only [symbolOk,Formula.subst,Term.subst_binary,Term.subst_one,substNum] at a
  exact a

def scanCode : compiled (bank U space r k u) Γ ((readerAt r k u).subst shrink) (reader space) :=
  putCode U space r k u (many space) 0 (readerAt r k u) rfl (shrinkOk (readerOk r k u))

def menuCode : compiled (bank U space r k u) Γ
    (r.value (Specialize.extra k) (shrink 0) (shrink 0) (shrink 1)) (tests space) := by
  have h := putCode U space r k u (Γ := Γ) (many space) 1 (r.menu k) rfl
    (shrinkOk (r.valid (Specialize.extra k) _ _ _))
  simp only [Engines.menu,Engines.value,Term.subst_ternary,Term.subst] at h
  exact h

def replyCode : compiled (bank U space r k u) Γ
    (Respond.value (Visible.wide space) r (shrink 0) (shrink 0) (shrink 1) ((readerAt r k u).subst shrink))
    (reply space) := by
  have h := putCode U space r k u (Γ := Γ) (many space) 2 (response space r (readerAt r k u)) rfl
    (shrinkOk (Respond.valid (Visible.wide space) r _ _ _ (readerOk r k u)))
  simp only [response,Respond.subValue,Term.subst] at h
  exact h

end Mount

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
