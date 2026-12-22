import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialRow
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120

namespace NumericOnly
open TreeScan Lowering
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs
open ObjectWalk (check world)
open ObjectWalk.DiagonalRead (ones accepts)
open SeedDenotation (translated tag arithmetic)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted (numberBody)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j r s : Term n}

open Bounds (inForm inAtom inTerm)
open Translation (split)
open SeedDescent.DepthFold (Check Blueprint Contract)
open SeedDenotation (termProof formProof atomEq sameEq smallerEq exEq negEq andEq pairOk)
namespace ScanRule
variable {z : Term n}

inductive Kind | atom | form
def ctx (z : Term n) := fst (snd z)
def top (z : Term n) := fst (snd (snd z))
def depth (z : Term n) := snd (snd (snd z))
def size (z : Term n) := Term.unary .succ (fst z)
def ready (z : Term n) := Formula.conj (envOk (size z) (ctx z))
  (.conj (expression (size z) (top z)) (expression (size z) (depth z)))
def inputs (h : Proof Δ (ready z)) : Scope Δ (size z) (ctx z) (top z) (depth z) :=
  ⟨h.conjLeft,h.conjRight.conjLeft,h.conjRight.conjRight⟩

def arg : Kind → Term n → Term n
  | .atom, x => cons .zero x
  | .form, x => x

def guard (k : Kind) (z d x : Term n) := inForm (SeedDescent.room z d) (arg k x)
def targetAt (k : Kind) (z d x : Term n) := value (top z) (depth z) (translated (arg k x) d)
def claim (k : Kind) (z d x p : Term n) := Formula.imp (.conj (ready z) (guard k z d x))
  (Assembly.checked p (size z) (ctx z) (targetAt k z d x))

def test (k : Kind) : Check where
  formula := claim k (.var 0) (.var 1) (.var 2) (.var 3)
  plain := .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.imp (.eq _ _) .falsum)) (.eq _ _)

def contract : Contract := ⟨SeedDenotation.FormLink.Task.test .term,test .atom,test .form⟩

open PathFold.Packed PRA.Specialize
theorem subValue {j : Nat} (σ : Fin n → Term j) :
    (value r d x).subst σ = value (r.subst σ) (d.subst σ) (x.subst σ) := by
  rw [value,Rename.plain]
  have eq : (fun i => (four r d x x i).subst σ) = four (r.subst σ) (d.subst σ) (x.subst σ) (x.subst σ) := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl
  rw [eq]
  rfl

theorem subClaim {j : Nat} (k : Kind) (σ : Fin n → Term j) :
    (claim k z d x p).subst σ = claim k (z.subst σ) (d.subst σ) (x.subst σ) (p.subst σ) := by
  cases k <;> simp only [claim,guard,targetAt,ready,Assembly.checked,seq,envOk,expression,
    inForm,Bounds.valid,Bounds.fitsWidth,Script.Scan.nonzeroTerm,Script.Scan.scopeValue,
    SeedDescent.room,Formula.neg,subValue,ctx,top,depth,size,arg,SeedDenotation.translated,
    fst,snd,Formula.subst,Pattern.substCons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one]

theorem atTest (k : Kind) (z d x p : Term n) :
    (test k).accepts z d x p = claim k z d x p := by
  unfold Check.accepts test
  rw [subClaim]
  rfl

def obtainRow {k : Kind} (h : Proof Δ ((test k).accepts z d x p))
    (r : Proof Δ (ready z)) (ok : Proof Δ (guard k z d x)) :
    Row Δ (size z) (ctx z) (targetAt k z d x) := by
  rw [atTest] at h
  exact ⟨p,h.impElim (.conjIntro r ok)⟩
end ScanRule
end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
