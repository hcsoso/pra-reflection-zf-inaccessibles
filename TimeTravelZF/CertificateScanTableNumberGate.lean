import TimeTravelZF.CertificateScanTableOrdinary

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

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Grid Lowering

namespace NumberGate
variable {p t : Program 2} {a : Key}

def condition (q : Program 3) (a : Key) (x g : Term n) :=
  match a with
  | .bind Γ A => Numeric.Menu.accepts q Γ A x g
  | .applyAt A t => Numeric.ApplyNumber.accepts A t x g

def test (q : Program 3) (a : Key) :=
  Inputs.Test.code (condition q a (.var (n := 2) 0) (.var 1))

theorem free (q : Program 3) (a : Key) (x g : Term n) :
    QuantifierFree (condition q a x g) := by
  cases a with
  | bind => exact .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
  | applyAt => exact .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

def args (u : Term n) : Fin 2 → Term n :=
  Fin.cases (Read.subject u) (Fin.cases (Read.context u) Fin.elim0)

theorem close (q : Program 3) (a : Key) (u : Term n) :
    (condition q a (.var 0) (.var 1)).subst (args u) = holds q u a := by
  cases a <;>
    simp only [condition,holds,Numeric.Menu.accepts,Numeric.ApplyNumber.accepts,
      Numeric.ApplyNumber.subject,Numeric.ApplyNumber.goal,unaryCell,Stock.cellTerm,
      tagTerm,mem,TreeScan.provesAt,TreeScan.push,val,lhs,tl,pair,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,
      Exit.neg,clashCell,deniedCtx,Numeric.context] <;> rfl

def fires (p : Program 2) (u : Term n) := Formula.eq (.app p (args u)) .one

def detect (gt : 3 < slot.arity) (q : Program 3) (a : Key) (u : Term n) :
    Procedure slot Δ (.imp (holds q u a) (fires (test q a) u)) := by
  have h := (Gates.reflect (Δ := Δ) gt (args u) _ (Inputs.Test.plainOf
    (free q a (.var 0) (.var 1)))).conjLeft
  rw [close] at h
  exact h

def evaluateGate (p : Program 2) (u : Term n) :
    ArithmeticRow Δ (.eq (.unary (Numeric.Menu.gate p) u) (.app p (args u))) := by
  have h := ArithmeticRow.evalUnary (Δ := Δ) (Fin.cases u Fin.elim0)
    (.binary p (Read.subject (.var 0)) (Read.context (.var 0)))
  simp only [Term.subst_binary,subjectSub,contextSub,Term.subst,Fin.cases_zero] at h
  exact h

def quiet (gt : 3 < slot.arity)
    (off : Procedure slot Δ (Formula.eq (.unary (Numeric.Menu.gate p) u) .one).neg) :
    Procedure slot Δ (fires p u).neg := by
  refine .impElim (.impIntro (.impIntro ?_)) off
  exact .impElim (.logical (.premise (.succ .zero)))
    (.chainEq gt (.small gt (evaluateGate p u)) (.logical (.premise .zero)))

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
