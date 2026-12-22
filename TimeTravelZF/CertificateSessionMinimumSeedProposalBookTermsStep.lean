import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSubShell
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

def pos (f : Term n) := Formula.eq f (.unary .succ (.unary .pred f))
def zeroContext (h : Proof Δ (.eq f .zero)) (a b g : Term n) :
    Proof Δ (.eq (oriented f a b g) (seq a b g)) :=
  mapTwo .nodeCode (Driver.chooseZero h _ _) (mapTwo .nodeCode
    (tagMap 8 (Driver.chooseZero h _ _)) (.refl _))

def posChoose (h : Proof Δ (pos f)) (a b : Term n) : Proof Δ (.eq (choose f a b) b) :=
  (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
def posContext (h : Proof Δ (pos f)) (a b g : Term n) :
    Proof Δ (.eq (oriented f a b g) (seq b a g)) :=
  mapTwo .nodeCode (posChoose h _ _) (mapTwo .nodeCode (tagMap 8 (posChoose h _ _)) (.refl _))

def unaryGraph (s : Term n) :=
  graph (arg s) (budget s) (.unary .pred (rem s)) .zero
def unaryNode (s v : Term n) :=
  choose (flag s) (succReadTree (arg s) (slot s) (unaryGraph s) (base s) v)
    (succGiveTree (arg s) (slot s) (unaryGraph s) (base s) v)

def unaryEq (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.eq (graph (term s) (budget s) (rem s) (slot s))
      (tagTerm 10 (targetJoin (unaryGraph s) (succAt (.unary .succ (slot s)))))) := by
  have q := shapeAt h t
  have cap := replaceBound (.refl _) (mapTwo .add q q) h.conjRight.conjLeft
  refine slotCases h.conjRight.conjRight.conjRight.conjLeft ?_
  intro i lt e
  let E := Formula.eq (slot s) (.numeral i)
  have a := (graphMap (PRA.under E q) (.refl (budget s)) (.refl (rem s)) e).eqTrans
    (EvaluationAt.succGraph i lt _ (PRA.under E cap))
  rw [← succCode] at a
  exact a.eqTrans (tagMap 10 (joinMap 9 (.refl _) (succMap (mapOne .succ e.symmEq))))

include S T in
def unaryCase (L : Library P) (h : Proof Δ (data s)) (t : Proof Δ (tag s 2))
    (kid : Proof Δ (valid P z (next s) v)) :
    Proof Δ (valid P z s (unaryNode s v)) := by
  have q := shapeAt h t
  have ok := Bounds.transport ((mapOne termArity q).eqTrans (Bounds.nextEq _)) h.conjLeft
  have hx := termFixed ok
  have ha := graphFixed (budget s) .zero ok (BodyInduction.backOne h.conjRight.conjLeft (tailLt h))
  have cg := h.conjRight.conjRight.conjRight.conjRight.conjLeft
  have child : Proof Δ (proofAt P z (oriented (flag s) (unaryGraph s) (rep (arg s) .zero)
      (AddressCode.liftO (base s))) v) := extract kid
  refine rewriteCtx (unaryEq h t) q ?_
  refine casesOf (zeroCases (flag s)) ?_ ?_
  · let E := Formula.eq (flag s) .zero
    have e : Proof (E :: Δ) E := assumeEq
    exact proofMap (zeroContext e _ _ _) (Driver.chooseZero e _ _)
      (succRead S T L _ (PRA.under E hx) (PRA.under E ha) (PRA.under E cg)
        (proofMap (zeroContext e _ _ _).symmEq (.refl _) (PRA.under E child)))
  · let E := pos (flag s)
    have e : Proof (E :: Δ) E := assumeEq
    exact proofMap (posContext e _ _ _) (posChoose e _ _)
      (succGive S T L _ (PRA.under E hx) (PRA.under E ha) (PRA.under E cg)
        (proofMap (posContext e _ _ _).symmEq (.refl _) (PRA.under E child)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
