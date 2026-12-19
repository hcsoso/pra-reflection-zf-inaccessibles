import TimeTravelZF.BoundaryTIFundedArchive
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction.Permanent
open Deduction.Permanent.Merge.Reserve.History
open Generate Generate.Command Generate.Command.Launch
open Travel.Funding (depth demand required)
open NumericBridge (Tower.grade)
variable {n k m : Nat} {Δ : List (Formula n)} {A : Signed.Formula}
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book (initialSite)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (localSite)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals
open TreeScan.Travel.Agreement
open TreeScan.Travel.Reindex (emptyFrame compiledTable)

def model (A : Signed.Formula) (ok : A.arity ≤ m) : Model :=
  ⟨A,Volume.bodies (Matrix.book A ok)⟩

def term (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  Term.app (Specialize.rootProgram k A ok) Term.var

def active (k : Nat) (policy : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  let M := model A ok
  let p := term k A ok
  localSite M k (Volume.controller k A ok) p (compiledTable (M.program k) p)
    .zero (M.tree k p) emptyFrame (Specialize.context k A (Reflection.variables m))
    (Batch.Mixed.now k policy (M.input k p) .zero)

def beginAt (k : Nat) (policy : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m)
    {Γ : List (Formula (m+1))} (seed : Proof Γ (Volume.checkedSeed k A ok)) :
    Proof Γ (active k policy A ok) := by
  let M := model A ok
  let p := term k A ok
  let σ : Fin 1 → Term (m+1) := Fin.cases p Fin.elim0
  have e : Proof Γ (.eq (M.tree k p) p) := .equation (.proj 0 σ)
  have h := Reader.change e.symmEq (.refl .zero) (Proof.conjLeft seed)
  exact initialSite M policy (.conjLeft h) (.conjRight h)

def beginInPRA (k : Nat) (policy : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m A) (.imp (NumberTerms.formula (Reflection.variables m) A).neg
        (active k policy A ok)))) :=
  Proof.close (.impIntro (.impIntro (beginAt k policy A ok
    (Volume.startAt k A ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
