import TimeTravelZF.BoundaryTIProvenanceMatch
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
open Answers

def evidence (A : Signed.Formula) (z w t : Term n) :=
  let f := quoted Signed.Term.var A
  let ys := vector A.arity t
  Formula.conj (compatible (sourceF z) f)
    (.conj (agreement (frameOf z) w (sourceF z) f)
    (.conj (slots w ys A.arity) (NumberTerms.formula ys A).neg))

theorem substEvidence (σ : Fin n → Term m) (A : Signed.Formula) (z w t : Term n) :
    (evidence A z w t).subst σ = evidence A (z.subst σ) (w.subst σ) (t.subst σ) := by
  simp only [evidence,compatible,Links.shape,Denials.rank,agreement,Partial.Walk.code,Env.nums,
    sourceF,frameOf,fst,snd,NumericBridge.quoted,Encode.val,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,substMatches,Answers.substFormula,substVector]

def tuple (A : Signed.Formula) (z w : Term n) :=
  Formula.ex (evidence A (rise z) (rise w) (.var 0))

def claim (A : Signed.Formula) (z : Term n) :=
  Formula.ex (tuple A (rise z) (.var 0))

theorem subRise (σ : Fin n → Term m) (t : Term n) :
    (rise t).subst (lift σ) = rise (t.subst σ) := by
  rw [rise,Term.subst_rename]
  exact (renameAfter t σ Fin.succ).symm

theorem substTuple (σ : Fin n → Term m) (A : Signed.Formula) (z w : Term n) :
    (tuple A z w).subst σ = tuple A (z.subst σ) (w.subst σ) := by
  change Formula.ex ((evidence A (rise z) (rise w) (.var 0)).subst (lift σ)) = _
  rw [substEvidence,subRise,subRise]
  rfl

theorem substClaim (σ : Fin n → Term m) (A : Signed.Formula) (z : Term n) :
    (claim A z).subst σ = claim A (z.subst σ) := by
  change Formula.ex ((tuple A (rise z) (.var 0)).subst (lift σ)) = _
  rw [substTuple,subRise]
  rfl

def assertClaim (h : Proof Δ (evidence A z w t)) : Proof Δ (claim A z) := by
  refine .exIntro w ?_
  rw [Formula.instantiate,substTuple,dropRise]
  change Proof Δ (tuple A z w)
  refine .exIntro t ?_
  rw [Formula.instantiate,substEvidence,dropRise,dropRise]
  exact h

def saveClaim (scope : A.arity ≤ xs.length) (h : Matches Δ w Signed.Term.var xs A.arity)
    (same : Proof Δ (compatible (sourceF z) (quoted Signed.Term.var A)))
    (link : Proof Δ (agreement (frameOf z) w (sourceF z) (quoted Signed.Term.var A)))
    (no : Proof Δ (NumberTerms.formula xs A).neg) : Proof Δ (claim A z) := by
  have neg := putAll [] xs (s := false) (A := A) no
  rw [List.nil_append,vectorSame (pack xs) scope (Nat.le_refl _)] at neg
  exact assertClaim (w := w) (t := pack xs) (.conjIntro same (.conjIntro link
    (.conjIntro (encode (packed h scope)) neg)))

end TimeTravelZF.Inaccessible.Induction.Provenance
