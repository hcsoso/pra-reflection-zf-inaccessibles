import TimeTravelZF.CertificateModeStart

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000


open Inaccessible.Induction.Transfer.Funded (Model)
open Travel.Agreement Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
open Annotation (counter)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → serviceMode, small → smallMode
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming checkEq → checkPrior, inspect → inspectPrior
namespace Mode
variable {t q₀ : Term n} {q : Program 1}

open Travel.Agreement.ProofTree.Depth.Ledger
open Travel.Agreement.ProofTree.Depth.Ledger renaming funded → fundedProgram
open Arithmetic.Certificate.GateCode (chain)

def rejectCatalogue (A : Aux.F) (h : Proof Δ (tag (Links.target t r)).neg) :
    Proof Δ (Formula.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one).neg := by
  refine .impIntro (.impElim (PRA.under _ h) ?_)
  have w := Minimum.Gate.read (Δ := Formula.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one :: Δ)
    A (k := Links.number r) (f := sourceF r) (j := Annotation.origin t) (v := Annotation.pivot t)
    (pc := counter t) (l := Annotation.left t) (w := Annotation.frame t) (u := Annotation.page t)
    (ctx := Links.context r) (xs := Annotation.deps t) (ann := Links.notes r) (refs := children r)
    (.logical (.premise .zero))
  exact (mapOne .leftCode (Proof.conjLeft (fieldsAt (.refl (Links.target t r))))).eqTrans
    (.conjLeft (.conjRight w))

def bypass (l : List Aux.F) (h : Proof Δ (tag (Links.target t r)).neg) :
    Proof Δ (.eq (.unary (chain l) (Links.target t r)) (.unary (chain []) (Links.target t r))) := by
  match l with
  | [] => exact .refl _
  | A :: l => exact Orient.selectNo (rejectCatalogue A h) (bypass l h)

def gateCongr (a b : Program 1) {p : Program 1}
    (e : Proof Δ (.eq (.unary q z) (.unary p z))) :
    Proof Δ (.eq (.unary (Internal.gate a b q) z) (.unary (Internal.gate a b p) z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  have left := gateEquation (Δ := Δ) a b q σ (.refl _) (.refl _)
  have right := gateEquation (Δ := Δ) a b p σ (.refl _) (.refl _)
  exact left.eqTrans ((mapThree .ifZero (.refl _)
    (mapThree .ifZero (.refl _) e (.refl _)) (.refl _)).eqTrans right.symmEq)

def fundedCongr {p : Program 1} (e : Proof Δ (.eq (.unary q z) (.unary p z))) :
    Proof Δ (.eq (.unary (fundedProgram q) z) (.unary (fundedProgram p) z)) :=
  gateCongr _ _ e

def branchCongr (a : Program 1) {p : Program 1}
    (e : Proof Δ (.eq (.unary q z) (.unary p z))) :
    Proof Δ (.eq (.unary (ifOne a (constNat 1 1) q) z) (.unary (ifOne a (constNat 1 1) p) z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  refine Orient.split (.eq (.app a σ) .one) ?_ ?_
  · have u : Proof (Formula.eq (.app a σ) .one :: Δ) (.eq (.app a σ) .one) := .logical (.premise .zero)
    exact (Orient.selectYes u (.refl _)).eqTrans (Orient.selectYes u (.refl _)).symmEq
  · have u : Proof ((Formula.eq (.app a σ) .one).neg :: Δ) (Formula.eq (.app a σ) .one).neg :=
      .logical (.premise .zero)
    exact (Orient.selectNo u (PRA.under _ e)).eqTrans (Orient.selectNo u (.refl _)).symmEq

def legacyMiss (M : Model) (k : Nat) (h : Proof Δ (tag (Links.target t r)).neg) :
    Proof Δ (.eq (.unary (legacyGate M k) (Links.target t r))
      (.unary (legacyGate baseline k) (Links.target t r))) :=
  branchCongr _ (fundedCongr (bypass M.catalogue h))

def chooseTarget (M : Model) (k : Nat) (t r : Term n) :
    Proof Δ (.eq (.unary (choose k (legacyGate M k)) (Links.target t r))
      (.unary (legacyGate M k) (Links.target t r))) := by
  refine Orient.split (tag (Links.target t r)) ?_ ?_
  · have hit := inside (Δ := tag (Links.target t r) :: Δ) (z := Links.target t r) (.logical (.premise .zero))
    let σ : Fin 1 → Term n := Fin.cases (Links.target t r) Fin.elim0
    exact (ternaryComp .ifZero flag (legacyGate baseline k) (legacyGate M k) σ hit
      (.refl _) (.refl _)).eqTrans (succBranch .zero _ _)
  · have miss : Proof ((tag (Links.target t r)).neg :: Δ) (tag (Links.target t r)).neg := .logical (.premise .zero)
    let σ : Fin 1 → Term n := Fin.cases (Links.target t r) Fin.elim0
    exact (ternaryComp .ifZero flag (legacyGate baseline k) (legacyGate M k) σ (outside miss)
      (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans (legacyMiss M k miss).symmEq)

end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
