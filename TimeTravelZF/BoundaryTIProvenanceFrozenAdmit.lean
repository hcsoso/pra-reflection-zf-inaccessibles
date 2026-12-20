import TimeTravelZF.BoundaryTIProvenanceFrozenRecover
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
namespace Frozen
variable {P : Formula 1} {base : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Cert.Vault.Special.Mixed (guarded selectLive selectZero extract)
variable {extra : Program 1}

def liveFrame (h : Proof Δ (late z)) : Proof Δ (nonzeroTerm (fst (frameOf z))) := by
  refine .impIntro ?_
  have zero : Proof (Formula.eq (fst (frameOf z)) .zero :: Δ) (Formula.eq (key z) .zero) :=
    (mapOne .leftCode ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero
  exact .impElim (.succNotZero (.numeral 10)) (endFit (replaceBound zero (.refl _) (PRA.under _ h)))

def passOld (extra : Program 1) (ok : Proof Δ (prior test z)) :
    Proof Δ (prior (broaden test extra) z) := by
  refine Orient.split (.eq (addressOf z) .zero) ?_ ?_
  · have zero : Proof (Formula.eq (addressOf z) .zero :: Δ) (Formula.eq (addressOf z) .zero) := assumeEq
    have gate := extract (gate := test) (w := frameOf z)
      ((selectZero _ _ zero).symmEq.eqTrans ((raw _ _).symmEq.eqTrans (PRA.under _ ok)))
    exact (raw _ _).eqTrans ((selectZero _ _ zero).eqTrans
      ((selectLive _ _ (.conjLeft gate)).eqTrans (Orient.selectYes (.conjRight gate) (.conjRight gate))))
  · exact (raw _ _).eqTrans (selectLive _ _ (.logical (.premise .zero)))

def passNew (miss : Proof Δ (prior test z).neg) (h : Proof Δ (added extra z)) :
    Proof Δ (prior (broaden test extra) z) := by
  have zero : Proof Δ (.eq (addressOf z) .zero) := by
    refine Orient.split (.eq (addressOf z) .zero) (.logical (.premise .zero)) ?_
    exact .absurd (.impElim (PRA.under _ miss)
      ((raw _ _).eqTrans (selectLive _ _ (.logical (.premise .zero)))))
  have live := liveFrame (.conjLeft h)
  have fail : Proof Δ (Formula.eq (.unary test z) .one).neg := by
    refine .impIntro (.impElim (PRA.under _ miss) ?_)
    exact (raw _ _).eqTrans ((selectZero _ _ (PRA.under _ zero)).eqTrans
      ((selectLive _ _ (PRA.under _ live)).eqTrans assumeEq))
  exact (raw _ _).eqTrans ((selectZero _ _ zero).eqTrans
    ((selectLive _ _ live).eqTrans (Orient.selectNo fail ((addedEq _ _).give h))))

def lateOf (truth : Proof Δ (intact test T g)) (hit : Proof Δ (mem g z))
    (miss : Proof Δ (prior test z).neg) : Proof Δ (late z) := by
  refine route truth hit (.absurd (.impElim (PRA.under _ miss) (.logical (.premise .zero)))) ?_
  intro j A _
  exact replaceBound (Proof.conjLeft (.logical (.premise .zero))).symmEq (.refl _)
    (Raise.numeralLe 11 (10+(j+1)) (by omega))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
