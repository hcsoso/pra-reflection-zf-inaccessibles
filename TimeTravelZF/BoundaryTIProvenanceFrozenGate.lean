import TimeTravelZF.BoundaryTIProvenanceFrozenMask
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

def added (extra : Program 1) (z : Term n) :=
  Formula.conj (late z) (.eq (.unary extra z) .one)

def broaden (test extra : Program 1) :=
  Program.ifOne test test (Inputs.Test.code (added extra (.var 0)))

def addedEq (extra : Program 1) (z : Term n) :
    Inputs.Test.Reflects (Fin.cases z Fin.elim0)
      (Inputs.Test.code (added extra (.var 0))) (added extra z) := by
  have r := Inputs.Test.correct (Fin.cases z Fin.elim0)
    (show QuantifierFree (added extra (.var (n := 1) 0)) from .conj (.eq _ _) (.eq _ _))
  simp only [added,late,key,hd,frameOf,fst,snd,Internal.lower,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,numberSubst,Term.subst,Fin.cases_zero] at r
  exact r

def raw (test : Program 1) (z : Term n) :
    Proof Δ (.eq (.binary (oldTest test) z .zero)
      (.ternary .ifZero (addressOf z)
        (.ternary .ifZero (fst (frameOf z)) .zero (.unary test z)) .one)) := by
  let ys : Fin 2 → Term n := Fin.cases z (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) z) := .equation (.proj 0 ys)
  have row := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys e))
  have tail := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys row))
  exact ternaryComp .ifZero _ _ _ ys (unaryComp .leftCode _ ys tail)
    (ternaryComp .ifZero _ _ _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys tail))
      (.equation (.zero ys)) (unaryComp test _ ys e)) (oneEq _)

def missed (ok : Proof Δ (prior (broaden test extra) z))
    (no : Proof Δ (prior test z).neg) :
    Proof Δ (.conj (.eq (addressOf z) .zero) (added extra z)) := by
  have zero : Proof Δ (.eq (addressOf z) .zero) := by
    refine Orient.split (.eq (addressOf z) .zero) (.logical (.premise .zero)) ?_
    exact .absurd (.impElim (PRA.under _ no)
      ((raw _ _).eqTrans (selectLive _ _ (.logical (.premise .zero)))))
  have gate := extract (gate := broaden test extra) (w := frameOf z)
    ((selectZero _ _ zero).symmEq.eqTrans ((raw _ _).symmEq.eqTrans ok))
  have fail : Proof Δ (Formula.eq (.unary test z) .one).neg := by
    refine .impIntro (.impElim (PRA.under _ no) ?_)
    exact (raw _ _).eqTrans ((selectZero _ _ (PRA.under _ zero)).eqTrans
      ((selectLive _ _ (PRA.under _ (.conjLeft gate))).eqTrans (.logical (.premise .zero))))
  exact .conjIntro zero ((addedEq extra z).take
    ((Orient.selectNo fail (.refl _)).symmEq.eqTrans (.conjRight gate)))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
