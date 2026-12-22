import TimeTravelZF.CertificateSessionMinimumSeedCargoRecords
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}


open History.Generate History.Generate.Command.Launch
open Reindex (emptyFrame compiledTable)
namespace BaseProof

open Arithmetic.Certificate.Uniform.Fields
open TimeTravelZF.Inaccessible.Induction.NumericBridge

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (Dynamic.cargoAt)
open TimeTravelZF.Inaccessible.Induction.Provenance (Frozen.rowArgs)
open Arithmetic.Certificate.Parameter

def core (k : Nat) : Formula 29 :=
  cargoWith (.eq .zero .zero) k (.var 21) (.var 27) (.var 0) (.var 1) (.var 17)
    (.var 18) (.var 10) (.var 19)

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Inaccessible.Induction.Provenance (Frozen.rowArgs)
open Arithmetic.Certificate.Uniform.Fields.LaunchBase (baseVector)

theorem subSetJournal {m : Nat} (σ : Fin m → Term n) (A : Formula m) :
    (setJournal (.eq .zero .zero) A).subst σ = setJournal (.eq .zero .zero) (A.subst σ) := by
  cases A <;> try rfl
  case conj a b =>
    cases a <;> try rfl
    case conj c d => cases d <;> first | rfl | simp only [setJournal,Formula.subst,Term.subst_zero]

theorem coreSub (k : Nat) (σ : Fin 29 → Term n) :
    (core k).subst σ = cargoWith (.eq .zero .zero) k (σ 21) (σ 27) (σ 0) (σ 1) (σ 17)
      (σ 18) (σ 10) (σ 19) := by
  let args := Frozen.rowArgs (Term.var (n := 29) 21) (.var 0) (.var 1) (.var 20) (.var 27) (.var 17)
    (.var 18) (.var 10) (.var 19) .zero .zero .zero .zero
  have W : core k = setJournal (.eq .zero .zero)
      (Arithmetic.Certificate.FamilyCode.left (Dynamic.rows (.zero 1) (.zero 3) k args)) := rfl
  rw [W, subSetJournal, Dynamic.subL, Dynamic.subRows]
  rfl

def supply (k : Nat) : Proof [] (.imp (Internal.lower (.var 2) (.numeral 35))
    ((core k).subst (baseVector k))) := by
  rw [coreSub]
  refine .impIntro ?_
  let Γ := [Internal.lower (Term.var (n := 4) 2) (.numeral 35)]
  have cash : Proof Γ (Internal.lower (.var 2) (.numeral 35)) := .logical (.premise .zero)
  have recs := registerRoot (Δ := Γ) k (.var 2) (.var 1) (.var 3) (.var 0)
  exact .conjIntro (.conjIntro recs.conjLeft (.conjIntro (.refl _) recs.conjRight.conjRight))
    (.conjIntro (checkSeed k (.var 1) (.var 0) cash)
      (pages k (.var 2) (.var 1) (.var 3) _))

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
