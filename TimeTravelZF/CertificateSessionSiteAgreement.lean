import TimeTravelZF.CertificateSessionSiteCatalog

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

def numericalReflect (z : Term n) :
    Inputs.Test.Reflects (Fin.cases z Fin.elim0) numericalTest (extraRow z) := by
  have h := Inputs.Test.correct (Fin.cases z Fin.elim0)
    (show QuantifierFree (extraRow (.var 0 : Term 1)) from .conj (.eq _ _)
      (.conj (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum))))
  simp only [extraRow,late,Inaccessible.Induction.Provenance.key,Internal.lower,signs,Frozen.secondGuard,
    Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical.numerical,
    Formula.neg,Links.shape,sourceF,hd,tl,frameOf,fst,snd,Term.subst_unary,Term.subst_binary,
    Formula.subst,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h


def inspectSame (eq : Proof Δ (.eq (.unary q z) (.unary p z))) :
    Proof Δ (.eq (.binary (inspectPrior q) z .zero) (.binary (inspectPrior p) z .zero)) :=
  (Frozen.raw q z).eqTrans ((mapThree .ifZero (.refl _)
    (mapThree .ifZero (.refl _) (.refl _) eq) (.refl _)).eqTrans (Frozen.raw p z).symmEq)

def screened (M : Model) (k : Nat) := site k (legacyGate M k) (Frozen.admitted M k)

def agreement (M : Model) (k : Nat) (z : Term n) :
    Proof Δ (.conj (.imp (prior (Frozen.admitted M k) z) (prior (screened M k) z))
      (.imp (prior (screened M k) z) (prior (Frozen.admitted M k) z))) := by
  let E := Formula.eq (.unary numericalTest z) .one
  let T := legacyGate M k
  let S := Frozen.admitted M k
  refine Orient.split E ?_ ?_
  · have eq : Proof (E :: Δ) (.eq (.unary (screened M k) z) (.unary S z)) :=
      Orient.selectYes (.logical (.premise .zero)) (.refl _)
    have e := inspectSame eq
    exact .conjIntro (.impIntro ((PRA.under _ e).eqTrans assumeEq))
      (.impIntro ((PRA.under _ e.symmEq).eqTrans assumeEq))
  · have eq : Proof (E.neg :: Δ) (.eq (.unary (screened M k) z) (.unary T z)) :=
      Orient.selectNo (.logical (.premise .zero)) (ordinaryEq M k z)
    have e := inspectSame eq
    refine .conjIntro (.impIntro ((PRA.under _ e).eqTrans ?_))
      (.impIntro (Frozen.passOld _ ((PRA.under _ e.symmEq).eqTrans assumeEq)))
    refine Orient.split (prior T z) (.logical (.premise .zero)) ?_
    let Γ := (prior T z).neg :: prior S z :: E.neg :: Δ
    have miss : Proof Γ (prior T z).neg := .logical (.premise .zero)
    have ok : Proof Γ (prior S z) := .logical (.premise (.succ .zero))
    have info := Frozen.detail (T := M.sentence) (test := T) ok miss
    have lateRow := Proof.conjLeft (Proof.conjRight (Frozen.missed ok miss))
    exact .absurd (.impElim (.logical (.premise (.succ (.succ .zero))))
      ((numericalReflect z).give (.conjIntro lateRow (.conjRight (.conjLeft info)))))

end Screen
end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded