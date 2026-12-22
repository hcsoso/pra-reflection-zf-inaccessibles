import TimeTravelZF.CertificateScanTableLookupLift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n} {k : Nat}

open Lift (rises monotone)

def inst (x y z u v : Term n) : Proof [] (monotone TreeScan.Inst.rule x y z u v) := by
  let p := unaryRule 7 TreeScan.Inst.principal TreeScan.Inst.child
  let Γ := [Formula.eq (.ternary TreeScan.Inst.rule x y z) .one, rises z v, rises y u]
  have h : Proof Γ (.eq (.ternary TreeScan.Inst.rule x y z) .one) := assumeEq
  have parts := gateElim (c := p) (xs := input x y z)
    (TreeScan.Inst.supplyEq (x := x) (.refl _) (.refl _)) (oneEq _) h
  have turn : Proof Γ (monotone p x y z u v) :=
    PRA.under _ (PRA.under _ (PRA.under _ (Lift.unary 7 _ _ _ _ _ _ _)))
  have nxt := Proof.impElim (Proof.impElim (Proof.impElim turn
    (.logical (.premise (.succ (.succ .zero))))) (.logical (.premise (.succ .zero)))) (.conjRight parts)
  exact .impIntro (.impIntro (.impIntro (gateIntro (xs := input x u v)
    (TreeScan.Inst.supplyEq (x := x) (.refl _) (.refl _)) (oneEq _) (.conjLeft parts) nxt)))

def split (x y z u v : Term n) : Proof [] (independent splitRule x y z u v) :=
  .impIntro ((splitTest x _ _ _ u v (.refl _) (.refl _) (.refl _)).intro
    ((splitTest x _ _ _ y z (.refl _) (.refl _) (.refl _)).elim assumeEq))

def successor (x y z u v : Term n) :
    Proof [] (independent (Literal.rule Literal.successorBody) x y z u v) := by
  refine .impIntro (Proof.eqTrans (Literal.ruleEq _ x u v (.refl _)) ?_)
  exact (Literal.ruleEq _ x y z (.refl _)).symmEq.eqTrans assumeEq

def ignore {p : Program 3} (pf : Proof [] (stable p)) : Proof [] (Lift.schema p) :=
  .impIntro (.impIntro (PRA.under _ (PRA.under _ pf)))

def move {p s t : Program 3} (gt : 3 < slot.arity) (step : Transfers slot s t)
    (pf : Proof [] (Lift.schema p))
    (bound : Slot.formulaPeak (Lift.schema p) < slot.arity)
    (hit : Procedure slot Δ (TreeScan.enabled p s x g)) :
    Procedure slot Δ (TreeScan.enabled p t x g) := by
  let l := TreeScan.lhs x
  let r := TreeScan.rhs x
  let σ : Fin 5 → Term n := Fin.cases x (Fin.cases (.unary (TreeScan.scan s) l)
    (input (.unary (TreeScan.scan s) r) (.unary (TreeScan.scan t) l) (.unary (TreeScan.scan t) r)))
  have row : Procedure slot Δ ((Lift.schema p).subst σ) := .fixed σ pf bound
  simp only [Lift.schema,monotone,rises,Formula.subst,Term.subst_ternary,Term.subst_one,Term.subst] at row
  exact join gt hit.conjLeft (((row.impElim (step l)).impElim (step r)).impElim hit.conjRight)

def pull {p s t : Program 3} (gt : 3 < slot.arity) (step : Transfers slot s t)
    (pf : Proof [] (Lift.schema p))
    (bound : Slot.formulaPeak (Lift.schema p) < slot.arity)
    (off : Procedure slot Δ (TreeScan.enabled p t x g).neg) :
    Procedure slot Δ (TreeScan.enabled p s x g).neg :=
  .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
    (move gt step pf bound (.logical (.premise .zero)))))) off

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
