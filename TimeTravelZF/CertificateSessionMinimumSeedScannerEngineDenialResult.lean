import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialCases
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

open TreeScan.Travel (pair)
variable {u : Term n}

def result (u g r d x p : Term n) :=
  let w := Term.unary .succ u
  Formula.imp (.conj (.conj (envOk w g) (.conj (expression w r) (expression w d)))
    (inForm (Descent.room u .zero) x))
    (Assembly.checked p w g (value r d (translated x .zero)))

def schema : Formula 6 := result (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem plain : QuantifierFree schema :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.imp (.eq _ _) .falsum)) (.eq _ _)

def args (u g r d x p : Term n) : Fin 6 → Term n :=
  Fin.cases u (Fin.cases g (Fin.cases r (Fin.cases d (Fin.cases x (Fin.cases p Fin.elim0)))))

theorem readSchema (u g r d x p : Term n) :
    schema.subst (args u g r d x p) = result u g r d x p := by
  simp only [schema,result,Assembly.checked,seq,envOk,expression,inForm,Bounds.valid,Bounds.fitsWidth,
    Script.Scan.nonzeroTerm,Script.Scan.scopeValue,Descent.room,Formula.neg,subValue,SeedDenotation.translated,
    Formula.subst,Pattern.substCons,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one]
  rfl

def actual (ok : Proof Δ (Uniform.admissible u x)) (s : Scope Δ (.unary .succ u) g r d) :
    Row Δ (.unary .succ u) g (value r d (translated x .zero)) := by
  let l := pair g (pair r d)
  let t := pair u l
  let p := plan.rules.form t .zero x
  have h : Proof Δ ((test .form).accepts t .zero x p) := casesProof.produce l ok
  rw [atTest] at h
  have a : Proof Δ (result (fst t) (ctx t) (top t) (depth t) x p) := h
  have b : Proof Δ (.eq (snd t) l) := pairFields.right _ _
  have c := (mapOne .rightCode b).eqTrans (pairFields.right g (pair r d))
  have eqs : ∀ i, Proof Δ (.eq (args (fst t) (ctx t) (top t) (depth t) x p i) (args u g r d x p i)) :=
    Fin.cases (pairFields.left _ _) (Fin.cases ((mapOne .leftCode b).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .leftCode c).eqTrans (pairFields.left _ _))
      (Fin.cases ((mapOne .rightCode c).eqTrans (pairFields.right _ _))
      (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i))))))
  have out : Proof Δ (result u g r d x p) := by
    rw [← readSchema] at a ⊢
    exact TreeScan.Travel.Inputs.Annotation.transport plain eqs a
  exact ⟨p,out.impElim (.conjIntro (.conjIntro s.env (.conjIntro s.room s.width))
    (Descent.widen (addZero u).symmEq (Bounds.initial ok)))⟩

end ScanRule

variable {G : Term 2}

def scope (env : Proof hypotheses (envOk width G)) : Scope hypotheses width G DenialCode.code (Carry.number width) :=
  ⟨env,denialOk,numeralOk _ _⟩

def proof (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (value DenialCode.code (Carry.number width) DenialCode.code) :=
  unary (scope env) (SeedDenotation.actualProof (.logical (.premise .zero))) 8
    (.impIntro (neg (.logical (.premise .zero)))) denialEq
    (ScanRule.actual (.logical (.premise .zero)) (scope env))

def stableRow (env : Proof hypotheses (envOk width G)) :
    Quote.Link hypotheses width G (Links.Inherit.lift DenialCode.code) DenialCode.code :=
  lifted (scope env) (proof env)

def widthRow (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (Links.fits DenialCode.code (Carry.number width)) :=
  wide (scope env) (proof env)

end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
