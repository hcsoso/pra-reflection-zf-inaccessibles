import TimeTravelZF.CertificateSessionSiteScreen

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


namespace Screen
open Frozen (late signs)
open Script.Scan
variable {p : Program 1}

open Travel.Agreement.ProofTree.Depth.Ledger
open Arithmetic.Certificate.GateCode (chain)
open Annotation (consEq)

def recognize (A : Aux.F) (ok : Proof Δ (.eq (.unary (Minimum.Gate.code A) z) .one)) :
    Proof Δ (catalog z) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  let v := fst (snd (fst (snd (snd (snd z)))))
  have data : Proof Δ (.eq (.app (.proj 0) σ) z) := .equation (.proj 0 σ)
  have rest := unaryComp .rightCode _ σ data
  have mid := unaryComp .rightCode _ σ rest
  have entry := unaryComp .leftCode _ σ (unaryComp .rightCode _ σ mid)
  have body := unaryComp .rightCode _ σ entry
  have id := unaryComp .leftCode _ σ mid
  have p1 := unaryComp .rightCode _ σ id
  have p2 := unaryComp .rightCode _ σ p1
  have p3 := unaryComp .rightCode _ σ p2
  have eq : Proof Δ (.eq (.unary (Minimum.Gate.code A) z)
      (.app (Inputs.Test.code (Minimum.Gate.schema A)) (Minimum.Gate.values (sourceF z) (frameOf z) v))) := by
    refine Proof.replaceArgs (f := Inputs.Test.code (Minimum.Gate.schema A))
      (xs := argumentTerms σ Minimum.Gate.fields) (ys := Minimum.Gate.values (sourceF z) (frameOf z) v)
      (.equation (.comp _ Minimum.Gate.fields σ)) ?_
    exact consEq (unaryComp .leftCode _ σ rest) (consEq (unaryComp .rightCode _ σ p3)
      (consEq (unaryComp .leftCode _ σ body) (fun i => Fin.elim0 i)))
  have h := (Inputs.Test.correct _ (Minimum.Gate.free A)).take (eq.symmEq.eqTrans ok)
  rw [Minimum.Gate.subst] at h
  exact .conjIntro (.conjLeft (.conjRight h))
    ((mapOne .leftCode (mapOne .pred (.conjLeft h))).eqTrans (headEq _ _))

def skip (l : List Aux.F) (absent : Proof Δ (catalog z).neg) :
    Proof Δ (.eq (.unary (chain l) z) (.unary (chain []) z)) := by
  match l with
  | [] => exact .refl _
  | A :: l =>
    have no : Proof Δ (Formula.eq (.unary (Minimum.Gate.code A) z) .one).neg :=
      .impIntro (.impElim (PRA.under _ absent) (recognize A (.logical (.premise .zero))))
    exact Orient.selectNo no (skip l absent)

def catalogReflect (z : Term n) :
    Inputs.Test.Reflects (Fin.cases z Fin.elim0) catalogTest (catalog z) := by
  have h := Inputs.Test.correct (Fin.cases z Fin.elim0)
    (show QuantifierFree (catalog (.var 0 : Term 1)) from .conj (.eq _ _) (.eq _ _))
  simp only [catalog,tag,sourceF,hd,frameOf,fst,snd,Term.subst_unary,
    Formula.subst,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def ordinaryEq (M : Model) (k : Nat) (z : Term n) :
    Proof Δ (.eq (.unary (ordinary k (legacyGate M k)) z) (.unary (legacyGate M k) z)) := by
  refine Orient.split (.eq (.unary catalogTest z) .one) (Orient.selectYes (.logical (.premise .zero)) (.refl _)) ?_
  have no : Proof ((Formula.eq (.unary catalogTest z) .one).neg :: Δ) (catalog z).neg :=
    .impIntro (.impElim (.logical (.premise (.succ .zero)))
      ((catalogReflect z).give (.logical (.premise .zero))))
  exact Orient.selectNo (.logical (.premise .zero))
    (branchCongr _ (fundedCongr (skip M.catalogue no))).symmEq

end Screen
end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded