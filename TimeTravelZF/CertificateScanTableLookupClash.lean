import TimeTravelZF.CertificateScanTableLookupDispatch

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

/-- Transport a positive scan answer, with the context and term arbitrary. -/
def Transfers (s : Slot 2) (p q : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (x : Term m), Procedure s Γ
    (rises (.unary (TreeScan.scan p) x) (.unary (TreeScan.scan q) x))

def independent (p : Program 3) (x y z u v : Term n) :=
  rises (.ternary p x y z) (.ternary p x u v)

def clash (x y z u v : Term n) : Proof [] (independent clashRule x y z u v) :=
  .impIntro ((clashTest x _ _ u v (.refl _) (.refl _)).intro
    ((clashTest x _ _ y z (.refl _) (.refl _)).elim assumeEq))

def lookup (es : List Index.Key) (x y z u v : Term n) :
    Proof [] (independent (Index.lookup es) x y z u v) :=
  .impIntro (Index.elim (x := x) (l := y) (r := z) es assumeEq
    (fun e h => .impIntro (Index.intro es e u v h assumeEq)))

def stable (p : Program 3) : Formula 5 :=
  independent p (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def changeChildren {p : Program 3} (pf : Proof [] (stable p))
    (bound : Slot.formulaPeak (stable p) < slot.arity) (a b : Program 3) (x : Term n) :
    Procedure slot Δ (rises (branchValue p a x) (branchValue p b x)) := by
  let v (f : Program 3) (i : Term n) := Term.unary (TreeScan.scan f) i
  let l := TreeScan.lhs x
  let r := TreeScan.rhs x
  let σ : Fin 5 → Term n := Fin.cases x (Fin.cases (v a l) (input (v a r) (v b l) (v b r)))
  have row : Procedure slot Δ ((stable p).subst σ) := .fixed σ pf bound
  simp only [stable,independent,rises,Formula.subst,Term.subst_ternary,Term.subst_one,Term.subst] at row
  exact row

def includeChoice {p r : Program 3} (gt : 3 < slot.arity) (path : TreeScan.Includes p r)
    (hit : Procedure slot Δ (.eq (branchValue p q x) .one)) :
    Procedure slot Δ (.eq (branchValue r q x) .one) := by
  match path with
  | .here => exact hit
  | .first path₁ =>
    refine .chainEq gt (.small gt (branch _ _ _ _)) ?_
    exact (switchAt gt _ _).conjLeft.impElim (includeChoice gt path₁ hit)
  | .second path₁ =>
    refine .chainEq gt (.small gt (branch _ _ _ _)) ?_
    exact (rightAt gt _ _).impElim (includeChoice gt path₁ hit)
termination_by structural path

def positive (gt : 3 < slot.arity) (yes : Procedure slot Δ (TreeScan.accepted q x)) :
    Procedure slot Δ (nonzeroTerm x) := by
  refine .impElim (.small gt ?_) yes
  refine .impIntro (.impIntro (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_))
  exact .eqTrans (ArithmeticRow.symmEq (.logical (.premise (.succ .zero))))
    (.eqTrans (.unary (TreeScan.scan q) (.logical (.premise .zero)))
      (Dynamic.Session.UnaryRead.scanZero q))

def clashToReader (space : Space slot)
    (bound : Slot.formulaPeak (stable clashRule) < slot.arity) (r : Program 3) :
    Transfers slot clashRule (Reader.scanner r) := by
  intro m Γ x
  have gt := space.wide
  let A := TreeScan.accepted clashRule x
  have h : Procedure slot (A :: Γ) A := .logical (.premise .zero)
  have nz := positive gt h
  have old := Procedure.chainEq gt (Procedure.symm gt (openScan space clashRule x nz)) h
  have yes := (changeChildren (Δ := A :: Γ) (clash _ _ _ _ _) bound clashRule (Reader.scanner r) x).impElim old
  exact .impIntro (.chainEq gt (openScan space (Reader.scanner r) x nz)
    (includeChoice gt (Reader.rules r).clash yes))

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
