import TimeTravelZF.CertificateSessionMinimumSeedProposalBookChain

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

namespace Numerals
open Ternary

open Library Library.Partial Lowering
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)


open Translation (lhsLt rhsLt)
namespace Discharge
def law (b d t : Term n) := Formula.imp (NumberLift.term t)
  (.conj (.eq (raised t .zero) t)
    (.conj (NumberLift.term (raised t d))
      (.eq (substNum Numerals.op b (raised t (.unary .succ d)) d) (raised t d))))

def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) :=
  .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
theorem sub (m i t : Term n) : (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m i t) = law m i t := by
  simp only [law,substNum,NumberLift.term,Elevate.num,Consistency.num,Evaluation.raw,
    raised,act,Ternary.run,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def write (h : Proof Δ (law m i t)) : Proof Δ (spec.claim m i t) := by
  rw [← sub] at h
  exact (Test.correct _ plain).give h
def read (h : Proof Δ (spec.claim m i t)) : Proof Δ (law m i t) := by
  rw [← sub]
  exact (Test.correct _ plain).take h


def varAt (b d j : Term n) : Proof Δ (law b d (tagTerm 0 j)) := by
  have hit : Proof Δ (upper d (plus (.unary .succ d) j)) := toUpper (fitOfGap (.refl _))
  have e := (mapThree Numerals.op (raiseVar j (.unary .succ d)) (.refl d) (.refl b)).eqTrans
    ((Numerals.variableAt replace _ _ _).eqTrans ((far b hit).eqTrans
      ((mapTwo .nodeCode (.refl _) ((mapOne .pred (succAdd d j)).eqTrans (predSucc _))).eqTrans
        (raiseVar j d).symmEq)))
  exact .impIntro (PRA.under _ (.conjIntro ((raiseVar j _).eqTrans (mapTwo .nodeCode (.refl _) (zeroAdd _)))
    (.conjIntro (NumberLift.termRewrite (raiseVar j d) (NumberLift.variableAt _)) e)))

def zeroAt (b d j : Term n) : Proof Δ (law b d (tagTerm 1 j)) := by
  refine .impIntro (.conjIntro (constant raiseIndex _ _ _) (.conjIntro
    (NumberLift.termRewrite (constant raiseIndex _ _ _) assumeEq) ?_))
  exact (mapThree Numerals.op (constant raiseIndex _ _ _) (.refl _) (.refl _)).eqTrans
    ((constant replace _ _ _).eqTrans (constant raiseIndex _ _ _).symmEq)
def empty (m d : Term n) : spec.Case m d .zero := by
    intro Γ _
    apply write
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (NumberLift.readEmpty.symmEq.eqTrans assumeEq))))
def other (m d x y : Term n) (h : Elevate.Miss Δ j 5) : Proof Δ (spec.claim m d (Translation.split j x y)) := by
    apply write
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 4 (by decide)))
      (NumberLift.head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ (NumberLift.readOther h x y))))))
def known (m d x y : Term n) (j : Nat) (lt : j < 5) : spec.Case m d (joinCode j x y) := by
    intro Γ h
    apply write
    match j with
    | 0 => exact varAt _ _ _
    | 1 => exact zeroAt _ _ _
    | 2 =>
      let A := NumberLift.term (joinCode 2 x y)
      have e := NumberLift.body ((NumberLift.succAt (pair x y)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 2) (pair x y))))
      have p := (PRA.under A u).impElim e
      refine .impIntro (.conjIntro ((branch2 raiseIndex _ _ _).eqTrans (mapTwo .nodeCode (.refl _) p.conjLeft))
        (.conjIntro (NumberLift.termRewrite (branch2 raiseIndex _ _ _)
          (NumberLift.next p.conjRight.conjLeft)) ?_))
      exact (mapThree Numerals.op (branch2 raiseIndex _ _ _) (.refl _) (.refl _)).eqTrans
        ((branch2 replace _ _ _).eqTrans
          ((mapTwo .nodeCode (.refl _) p.conjRight.conjRight).eqTrans (branch2 raiseIndex _ _ _).symmEq))
    | 3 =>
      let A := NumberLift.term (joinCode 3 x y)
      have e := NumberLift.parts ((NumberLift.plusAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read (spec.usePrior h (WidthScan.less d (lhsLt (.numeral 3) x y)))
      have r := read (spec.usePrior h (WidthScan.less d (rhsLt (.numeral 3) x y)))
      have p := (PRA.under A l).impElim e.conjLeft
      have q := (PRA.under A r).impElim e.conjRight
      refine .impIntro (.conjIntro ((branch3 raiseIndex _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode p.conjLeft q.conjLeft)))
        (.conjIntro (NumberLift.termRewrite (branch3 raiseIndex _ _ _ _)
          (NumberLift.plus p.conjRight.conjLeft q.conjRight.conjLeft)) ?_))
      exact (mapThree Numerals.op (branch3 raiseIndex _ _ _ _) (.refl _) (.refl _)).eqTrans
        ((branch3 replace _ _ _ _).eqTrans
          ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode p.conjRight.conjRight q.conjRight.conjRight)).eqTrans (branch3 raiseIndex _ _ _ _).symmEq))
    | 4 =>
      let A := NumberLift.term (joinCode 4 x y)
      have e := NumberLift.parts ((NumberLift.timesAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read (spec.usePrior h (WidthScan.less d (lhsLt (.numeral 4) x y)))
      have r := read (spec.usePrior h (WidthScan.less d (rhsLt (.numeral 4) x y)))
      have p := (PRA.under A l).impElim e.conjLeft
      have q := (PRA.under A r).impElim e.conjRight
      refine .impIntro (.conjIntro ((branch4 raiseIndex _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode p.conjLeft q.conjLeft)))
        (.conjIntro (NumberLift.termRewrite (branch4 raiseIndex _ _ _ _)
          (NumberLift.times p.conjRight.conjLeft q.conjRight.conjLeft)) ?_))
      exact (mapThree Numerals.op (branch4 raiseIndex _ _ _ _) (.refl _) (.refl _)).eqTrans
        ((branch4 replace _ _ _ _).eqTrans
          ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode p.conjRight.conjRight q.conjRight.conjRight)).eqTrans (branch4 raiseIndex _ _ _ _).symmEq))
    | j+5 => exact False.elim (by omega)

def search (m d j x y : Term n) (k : Nat) (bound : k ≤ 5) :
    ∀ (Γ : List (Formula n)), Elevate.Miss Γ j k →
      Proof Γ (spec.prior (WidthScan.key (Translation.split j x y) d) m) →
      Proof Γ (spec.claim m d (Translation.split j x y)) := by
  by_cases lt : k < 5
  · have ih := @search m d j x y (k+1) lt
    intro Γ no h
    let E := Formula.eq j (.numeral k)
    refine casesOf (P := E) (Q := E.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
    · exact spec.changeCase (mapTwo .nodeCode (assumeEq : Proof (E :: Γ) E) (.refl _))
        (PRA.under _ h) (known m d x y k lt)
    · refine ih _ ?_ (PRA.under _ h)
      intro i hi
      by_cases e : i = k
      · subst i
        exact .logical (.premise .zero)
      exact PRA.under _ (no i (by omega))

  · have e : k = 5 := by omega
    subst k
    intro Γ no _
    exact other m d x y no
termination_by 5 - k


def localRule : spec.Local :=
  spec.assemble empty
    (fun m d j x y Γ => search m d j x y 0 (by decide) Γ (fun _ lt => False.elim (by omega)))


def discharge (b d : Term n) (h : Proof Δ (NumberLift.term t)) :
    Proof Δ (.conj (.eq (raised t .zero) t)
      (.conj (NumberLift.term (raised t d))
        (.eq (substNum Numerals.op b (raised t (.unary .succ d)) d) (raised t d)))) :=
  (read (spec.prove localRule b d t)).impElim h

end Discharge
end Numerals
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
