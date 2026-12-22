import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsStep
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
open Inaccessible.Induction.Transfer (Book variableRead variableGive)
open Inaccessible.Induction.Transfer.Index (Idx entry)
open Opening.Specialize (Support numberStep objectStep applyTree start beginBook)
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Aux Aux.Replay
open NumberLift (canonical)
open Shape (Arg wrap allowed goalCode code realize trivialEnv recipe chain derive zeroRead repAt)
open Elevate (tagMap joinMap)
open Aux.Rows (represents)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete)

def firstGraph (s : Term n) :=
  graph (Descend.lhs s) (budget s) (minusTwo (rem s)) .one
def secondGraph (s : Term n) :=
  graph (Descend.rhs s) (budget s) (minusTwo (rem s)) .zero
def binaryNode (k : Nat) (s v w : Term n) :=
  choose (flag s)
    (binaryReadTree k (Descend.lhs s) (Descend.rhs s) (slot s) (firstGraph s) (secondGraph s) (base s) v w)
    (binaryGiveTree k (Descend.lhs s) (Descend.rhs s) (slot s) (firstGraph s) (secondGraph s) (base s) v w)
def binaryEq {k : Nat} (lo : 3 ≤ k) (hi : k < 5) (h : Proof Δ (data s)) (t : Proof Δ (tag s k)) :
    Proof Δ (.eq (graph (term s) (budget s) (rem s) (slot s))
      (ex2 (binaryInner k (slot s) (firstGraph s) (secondGraph s)))) := by
  have q := bothAt h t
  have cap := replaceBound (.refl _) (mapTwo .add q q) h.conjRight.conjLeft
  refine slotCases h.conjRight.conjRight.conjRight.conjLeft ?_
  intro i lt e
  let E := Formula.eq (slot s) (.numeral i)
  have a := (graphMap (PRA.under E q) (.refl (budget s)) (.refl (rem s)) e).eqTrans
    (EvaluationAt.binaryGraph i lt _ k lo hi (PRA.under E cap))
  rw [← binaryCode] at a
  exact a.eqTrans (tagMap 10 (tagMap 10 (joinMap 9 (.refl _)
    (joinMap 9 (.refl _) (binaryMap k (mapOne .succ (mapOne .succ e.symmEq)))))))

def parts {k : Nat} (lo : 3 ≤ k) (hi : k < 5) (h : Proof Δ (data s)) (t : Proof Δ (tag s k)) :
    Proof Δ (.conj (Bounds.inTerm (width s) (Descend.lhs s))
        (Bounds.inTerm (width s) (Descend.rhs s))) := by
  have e := mapOne termArity (bothAt h t)
  match k with
  | 3 => exact Bounds.splitAt (e.eqTrans (Bounds.plusEq _ _)) h.conjLeft
  | 4 => exact Bounds.splitAt (e.eqTrans (Bounds.timesEq _ _)) h.conjLeft
  | 0 | 1 | 2 | _+5 => omega

include S T in
def binaryCase {k : Nat} (L : Library P) (lo : 3 ≤ k) (hi : k < 5) (h : Proof Δ (data s))
    (t : Proof Δ (tag s k)) (l : Proof Δ (valid P z (left s) v))
    (r : Proof Δ (valid P z (right s) w)) :
    Proof Δ (valid P z s (binaryNode k s v w)) := by
  have q := bothAt h t
  have ok := parts lo hi h t
  have hx := termFixed ok.conjLeft
  have hy := termFixed ok.conjRight
  have ha := graphFixed (budget s) .one ok.conjLeft (BodyInduction.backTwo h.conjRight.conjLeft (lhsLt h t))
  have hb := graphFixed (budget s) .zero ok.conjRight (BodyInduction.backTwo h.conjRight.conjLeft (rhsLt h t))
  have cg := h.conjRight.conjRight.conjRight.conjRight.conjLeft
  have p : Proof Δ (proofAt P z (oriented (flag s) (firstGraph s) (rep (Descend.lhs s) .one)
      (twiceUp (base s))) v) := extract l
  have u : Proof Δ (proofAt P z (oriented (flag s) (secondGraph s) (rep (Descend.rhs s) .zero)
      (twiceUp (base s))) w) := extract r
  refine rewriteCtx (binaryEq lo hi h t) q ?_
  refine casesOf (zeroCases (flag s)) ?_ ?_
  · let E := Formula.eq (flag s) .zero
    have e : Proof (E :: Δ) E := assumeEq
    exact proofMap (zeroContext e _ _ _) (Driver.chooseZero e _ _)
      (binaryRead S T L k lo hi _ (PRA.under E hx) (PRA.under E hy)
        (PRA.under E ha) (PRA.under E hb) (PRA.under E cg)
        (proofMap (zeroContext e _ _ _).symmEq (.refl _) (PRA.under E p))
        (proofMap (zeroContext e _ _ _).symmEq (.refl _) (PRA.under E u)))
  · let E := pos (flag s)
    have e : Proof (E :: Δ) E := assumeEq
    exact proofMap (posContext e _ _ _) (posChoose e _ _)
      (binaryGive S T L k lo hi _ (PRA.under E hx) (PRA.under E hy)
        (PRA.under E ha) (PRA.under E hb) (PRA.under E cg)
        (proofMap (posContext e _ _ _).symmEq (.refl _) (PRA.under E p))
        (proofMap (posContext e _ _ _).symmEq (.refl _) (PRA.under E u)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
