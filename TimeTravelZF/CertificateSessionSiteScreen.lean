import TimeTravelZF.CertificateSessionReadSetKeys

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

def catalog (z : Term n) := Formula.conj (tag z) (.eq (hd (sourceF z)) (.numeral 11))
def extraRow (z : Term n) := Formula.conj (late z) (signs (sourceF z))
def catalogTest := Inputs.Test.code (catalog (.var 0 : Term 1))
def numericalTest := Inputs.Test.code (extraRow (.var 0 : Term 1))

def ordinary (k : Nat) (q : Program 1) := ifOne catalogTest q (legacyGate baseline k)
def site (k : Nat) (q p : Program 1) := ifOne numericalTest p (ordinary k q)

def catalogRead (gt : 3 < slot.arity) (z : Term n) :
    Procedure slot Δ (Gates.relates (catalog z) (.unary catalogTest z)) := by
  have h := Gates.testLaw (Δ := Δ) (by decide : 1 ≠ 3) gt (Fin.cases z Fin.elim0)
    (catalog (.var 0)) (Inputs.Test.plainOf (.conj (.eq _ _) (.eq _ _)))
  simp only [catalog,tag,sourceF,hd,frameOf,fst,snd,Term.subst_unary,
    Formula.subst,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def numericalRead (gt : 3 < slot.arity) (z : Term n) :
    Procedure slot Δ (Gates.relates (extraRow z) (.unary numericalTest z)) := by
  have h := Gates.testLaw (Δ := Δ) (by decide : 1 ≠ 3) gt (Fin.cases z Fin.elim0)
    (extraRow (.var 0)) (Inputs.Test.plainOf (.conj (.eq _ _)
      (.conj (.imp (.eq _ _) .falsum) (.imp (.eq _ _) (.imp (.eq _ _) .falsum)))))
  simp only [extraRow,late,Inaccessible.Induction.Provenance.key,Internal.lower,signs,Frozen.secondGuard,
    Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical.numerical,
    Formula.neg,Links.shape,sourceF,hd,tl,frameOf,fst,snd,Term.subst_unary,Term.subst_binary,
    Formula.subst,numberSubst,Term.subst,Fin.cases_zero] at h
  exact h

def off {P : Formula n} {test : Program 1} (gt : 3 < slot.arity)
    (h : Procedure slot Δ (Gates.relates P (.unary test z))) (a b : Program 1)
    (no : Procedure slot Δ P.neg) :
    Procedure slot Δ (.eq (.unary (ifOne test a b) z) (.unary b z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  have read := Gates.selection (Δ := Δ) (.refl (.app test σ)) (.refl (.app a σ)) (.refl (.app b σ))
  exact (Gates.choose gt read).conjRight.impElim (Service.deny gt h.conjRight no)

def onBranch {P : Formula n} {test : Program 1} (gt : 3 < slot.arity)
    (h : Procedure slot Δ (Gates.relates P (.unary test z))) (a b : Program 1)
    (yes : Procedure slot Δ P) :
    Procedure slot Δ (.eq (.unary (ifOne test a b) z) (.unary a z)) := by
  let σ : Fin 1 → Term n := Fin.cases z Fin.elim0
  have read := Gates.selection (Δ := Δ) (.refl (.app test σ)) (.refl (.app a σ)) (.refl (.app b σ))
  exact (Gates.choose gt read).conjLeft.impElim (h.conjLeft.impElim yes)

def sameTest (gt : 3 < slot.arity)
    (e : Procedure slot Δ (.eq (.unary q z) (.unary p z))) :
    Procedure slot Δ (.eq (.binary (inspectPrior q) z .zero) (.binary (inspectPrior p) z .zero)) :=
  .impElim (.small gt (.impIntro (inspectEq (.logical (.premise .zero))))) e

def regular (gt : 3 < slot.arity) (k : Nat) (q p : Program 1)
    (no : Procedure slot Δ (extraRow z).neg) :
    Procedure slot Δ (.eq (.binary (inspectPrior (site k q p)) z .zero)
      (.binary (inspectPrior (ordinary k q)) z .zero)) :=
  sameTest gt (off gt (numericalRead gt z) _ _ no)

def fixedSite (gt : 3 < slot.arity) (k : Nat) (q p : Program 1)
    (no : Procedure slot Δ (extraRow z).neg)
    (absent : Procedure slot Δ (catalog z).neg) :
    Procedure slot Δ (.eq (.binary (inspectPrior (site k q p)) z .zero)
      (.binary (inspectPrior (legacyGate baseline k)) z .zero)) :=
  .chainEq gt (regular gt k q p no) (sameTest gt (off gt (catalogRead gt z) _ _ absent))

end Screen
end Mode
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded