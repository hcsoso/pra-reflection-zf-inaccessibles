import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetCalls

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace SetNumbers
open Rename.Embed (embedded)

def constantAt (f k : Term n) :=
  Formula.eq (.binary (Library.Partial.Walk.run true) f (fst k))
    (.binary (Library.Partial.Walk.run true) f (snd k))

def change (e : Proof Δ (.eq f g)) (ok : Proof Δ (constantAt g k)) :
    Proof Δ (constantAt f k) :=
  (mapTwo (Library.Partial.Walk.run true) e (.refl _)).eqTrans (ok.eqTrans
    (mapTwo (Library.Partial.Walk.run true) e.symmEq (.refl _)))

def atom (j : Nat) (lt : j < 5) (x k : Term n) : Proof Δ (constantAt (tagTerm j x) k) := by
  have law (a : Term n) := (Library.Partial.Walk.start (Δ := Δ) true (tagTerm j x) a).eqTrans
    (Library.Partial.Walk.atom true j lt x _ _)
  exact (law (fst k)).eqTrans (law (snd k)).symmEq

def negative (old : Proof Δ (constantAt f k)) : Proof Δ (constantAt (neg f) k) :=
  (Cert.Vault.Dynamic.negative true f _).eqTrans ((mapTwo .nodeCode (.refl _) old).eqTrans
    (Cert.Vault.Dynamic.negative true f _).symmEq)

def bind (old : Proof Δ (constantAt f k)) : Proof Δ (constantAt (tagTerm 10 f) k) :=
  (Cert.Vault.Dynamic.object true f _).eqTrans ((mapTwo .nodeCode (.refl _) old).eqTrans
    (Cert.Vault.Dynamic.object true f _).symmEq)

def both (l : Proof Δ (constantAt a k)) (r : Proof Δ (constantAt b k)) :
    Proof Δ (constantAt (joinCode 9 a b) k) :=
  (Cert.Vault.Dynamic.conjunction true a b _).eqTrans
    ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode l r)).eqTrans
      (Cert.Vault.Dynamic.conjunction true a b _).symmEq)

def claim (f k : Term n) :=
  Formula.imp (fitsAt (arity f) f) (constantAt (embedded f) k)
def schema : Formula 2 := claim (.var 0) (.var 1)
theorem free : QuantifierFree schema := .imp (.imp (.eq _ _) .falsum) (.eq _ _)
theorem inst (f k : Term n) : schema.subst (Path.binaryArgs f k) = claim f k := by
  simp only [schema,claim,fitsAt,arity,nonzeroTerm,Formula.neg,constantAt,embedded,
    Path.binaryArgs,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl

def test := Test.code schema
def below (k i : Term n) := Inputs.passes test i k

def earlier (ih : Proof Δ (below k i)) (lt : Proof Δ (Internal.lower i (.unary .succ f)))
    (sc : Proof Δ (fitsAt d f)) : Proof Δ (constantAt (embedded f) k) := by
  have h := (Test.correct (Path.binaryArgs f k) free).take (Inputs.read ih lt)
  rw [inst] at h
  exact .impElim h (Support.Check.Origin.Weight.normalize sc)

def cases (ih : Proof Δ (below k f)) (sc : Proof Δ (fitsAt d f)) :
    Proof Δ (constantAt (embedded f) k) := by
  refine byFormula sc ?_
  intro j lt
  refine .impIntro ?_
  have eq : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f (tagTerm j (tl f))) := assumeEq
  have shift {h : Term n} (e : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f h)) :=
    (mapTwo (Inputs.check test) e.symmEq (.refl k)).eqTrans (PRA.under _ ih)
  have scope := liveEq (mapTwo scopedZF (.refl d) eq) (PRA.under _ sc)
  refine change (mapOne TriggerKeys.embedCode eq) ?_
  match j with
  | 0 =>
    exact change ((mapOne TriggerKeys.embedCode (syntaxPair 0 _)).eqTrans
      (Rename.embedAtom 0 (by decide) _ _)) (atom 0 (by decide) _ _)
  | 1 =>
    exact change ((mapOne TriggerKeys.embedCode (syntaxPair 1 _)).eqTrans
      (Rename.embedAtom 1 (by decide) _ _)) (atom 1 (by decide) _ _)
  | 2 =>
    exact change (embedNeg _) (negative (earlier (shift eq) (bodySmaller _ _)
      (liveEq (negScope d _) scope)))
  | 3 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 3 (tl f)) :: Δ) 3 (tl f)
    have children := joinScope (liveEq (mapTwo scopedZF (.refl _) e) scope)
    have prev := shift (eq.eqTrans e)
    exact change ((mapOne TriggerKeys.embedCode e).eqTrans (embedJoin _ _))
      (both (earlier prev (leftSmaller _ _ _) (.conjLeft children))
        (earlier prev (rightSmaller _ _ _) (.conjRight children)))
  | 4 => exact change (embedExists _) (bind (earlier (shift eq) (bodySmaller _ _) (existsScope scope)))
  | j+5 => exact False.elim (by omega)

def advance (ih : Proof Δ (below k i)) : Proof Δ (below k (.unary .succ i)) := by
  have h : Proof Δ (claim i k) := .impIntro (cases (PRA.under _ ih) (branchAssumption _))
  rw [← inst] at h
  exact (Inputs.yes ((Test.correct _ free).give h)).eqTrans ih

def all (k i : Term n) : Proof Δ (below k i) := by
  let A := Inputs.passes test (.var 0) (rise k)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test k
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (k := rise k) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def pure (k : Term n) (P : ObjectWalk.Scoped.Presentation Δ d f) :
    Proof Δ (constantAt f k) :=
  change P.eq (earlier (all k (.unary .succ P.code)) (withinSelf _) P.scope)

def agreement (h : Proof Δ (constantAt f (pair (Env.nums w) (Env.nums v)))) :
    Proof Δ (Cert.Vault.Correspondence.agreement w v f f) :=
  (mapTwo (Library.Partial.Walk.run true) (.refl _) (pairFields.left _ _).symmEq).eqTrans
    (h.eqTrans (mapTwo (Library.Partial.Walk.run true) (.refl _) (pairFields.right _ _)))

end SetNumbers
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
