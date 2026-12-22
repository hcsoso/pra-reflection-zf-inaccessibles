import TimeTravelZF.CertificateScanTableLookupNumbers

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
variable {m : Nat}

theorem holdsSub (σ : Fin n → Term m) (p : Program 3) (u : Term n) (a : Key) :
    (holds p u a).subst σ = holds p (u.subst σ) a := by
  cases a <;>
    simp only [holds,Numeric.Menu.accepts,Numeric.ApplyNumber.accepts,
      Numeric.ApplyNumber.subject,Numeric.ApplyNumber.goal,unaryCell,Stock.cellTerm,
      tagTerm,mem,TreeScan.provesAt,TreeScan.push,val,lhs,tl,pair,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,
      subjectSub,contextSub,Exit.neg,clashCell,deniedCtx,Numeric.context]

theorem noNumbersSub (σ : Fin n → Term m) (p : Program 3) (u : Term n) (as : List Key) :
    (noNumbers p u as).subst σ = noNumbers p (u.subst σ) as := by
  induction as with
  | nil => simp only [noNumbers,Formula.subst,Term.subst_zero]
  | cons a as ih => simp only [noNumbers,Formula.neg,Formula.subst,holdsSub,ih]

def numbersLaw (es : List Index.Key) (u : Term n) :=
  Formula.imp (noNumbers base u (keysOf es)) (.imp (absent u (ordinary es)) (absent u es))

def numbersProof (es : List Index.Key) (sub : es ⊆ Index.entries) (u : Term n) :
    Proof [] (numbersLaw es u) :=
  .impIntro (.impIntro (rebuildNumbers es sub (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))

def numbersAt (es : List Index.Key) (sub : es ⊆ Index.entries)
    (bound : Slot.formulaPeak (numbersLaw es (.var (n := 1) 0)) < slot.arity) (u : Term n) :
    Procedure slot Δ (numbersLaw es u) := by
  let σ : Fin 1 → Term n := Fin.cases u Fin.elim0
  have h : Procedure slot Δ ((numbersLaw es (.var (n := 1) 0)).subst σ) :=
    .fixed σ (numbersProof es sub _) bound
  simp only [numbersLaw,Formula.subst,noNumbersSub,absentSub,Term.subst] at h
  exact h

/-- A witness tests the actual child. Only its positive check changes
when the two lookup layers are included in the scanning program. -/
def moveNumber (room : Room slot) (r b : Program 3) (a : Key)
    (h : Procedure slot Δ (holds base u a)) : Procedure slot Δ (holds (full r b) u a) := by
  cases a with
  | applyAt => exact h
  | bind Γ A =>
    have gt := room.book.room.scan.wide
    exact join gt h.conjLeft (join gt h.conjRight.conjLeft
      (join gt h.conjRight.conjRight.conjLeft
        (moveCheck room.book.room.scan (toFull room r b) h.conjRight.conjRight.conjRight)))

def pullNumbers (room : Room slot) (r b : Program 3) (as : List Key)
    (h : Procedure slot Δ (noNumbers (full r b) u as)) :
    Procedure slot Δ (noNumbers base u as) := by
  match as with
  | [] => exact h
  | a :: as =>
    refine join room.book.room.scan.wide (.impElim (.impIntro (.impIntro ?_)) h.conjLeft)
      (pullNumbers room r b as h.conjRight)
    exact .impElim (.logical (.premise (.succ .zero)))
      (moveNumber room r b a (.logical (.premise .zero)))
termination_by structural as


end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
