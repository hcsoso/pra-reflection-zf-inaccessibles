import TimeTravelZF.CertificateScanTableLookupClash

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

open Lift (rises)

def choice (x y u v : Term n) :=
  Formula.imp (rises x u) (.imp (rises y v) (rises (TreeScan.choose x y) (TreeScan.choose u v)))

def choiceProof (x y u v : Term n) : Proof [] (choice x y u v) := by
  refine .impIntro (.impIntro (.impIntro (TreeScan.chooseCases (x := x) (y := y) assumeEq ?_ ?_)))
  · exact .impIntro (firstChoice v (.impElim
      (.logical (.premise (.succ (.succ (.succ .zero))))) assumeEq))
  · exact .impIntro (secondChoice u (.impElim
      (.logical (.premise (.succ (.succ .zero)))) assumeEq))

def choiceAt (gt : 3 < slot.arity) (x y u v : Term n) :
    Procedure slot Δ (choice x y u v) := by
  let A : Formula 4 := choice (.var 0) (.var 1) (.var 2) (.var 3)
  let σ : Fin 4 → Term n := Fin.cases x (input y u v)
  have b : Slot.formulaPeak A < 4 := by decide
  have h : Procedure slot Δ (A.subst σ) := .fixed σ (choiceProof _ _ _ _) (Nat.lt_of_lt_of_le b gt)
  simp only [A,choice,rises,TreeScan.choose,requireOne,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst] at h
  exact h

def oldSide {p : Program 3} (gt : 3 < slot.arity) (step : Transfers slot p q)
    (a b : Program 3) (x : Term n) :
    Procedure slot Δ (rises (branchValue (legacy p) a x) (branchValue (legacy q) b x)) := by
  let A := Formula.eq (branchValue (legacy p) a x) .one
  have y : Procedure slot (A :: Δ) A := .logical (.premise .zero)
  exact .impIntro (.chainEq gt (.small gt (legacyRow q b x)) ((step x).impElim
    (.chainEq gt (.small gt (legacyRow p a x).symmEq) y)))

def liftOverlay {p : Program 3} (space : Space slot) (step : Transfers slot p q)
    (a : Program 3) (pf : Proof [] (stable a))
    (bound : Slot.formulaPeak (stable a) < slot.arity) :
    Transfers slot (overlay p a) (overlay q a) := by
  intro m Γ x
  let s := overlay p a
  let t := overlay q a
  let A := TreeScan.accepted s x
  have gt := space.wide
  have h : Procedure slot (A :: Γ) A := .logical (.premise .zero)
  have nz := positive gt h
  have hit := Procedure.chainEq gt (Procedure.symm gt (openScan space s x nz)) h
  have old := Procedure.chainEq gt (Procedure.symm gt (.small gt (branch (legacy p) a s x))) hit
  have l := oldSide (Δ := A :: Γ) gt step s t x
  have r := changeChildren (Δ := A :: Γ) pf bound s t x
  have new := (((choiceAt gt _ _ _ _).impElim l).impElim r).impElim old
  exact .impIntro (.chainEq gt (openScan space t x nz)
    (.chainEq gt (.small gt (branch (legacy q) a t x)) new))

def toMiddle (space : Space slot)
    (small : Slot.formulaPeak (stable clashRule) < slot.arity)
    (wide : Slot.formulaPeak (stable FixedBook.listRule) < slot.arity)
    (r : Program 3) : Transfers slot base (FixedBook.middle r) :=
  liftOverlay space (clashToReader space small r) FixedBook.listRule
    (lookup Index.entries _ _ _ _ _) wide

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
