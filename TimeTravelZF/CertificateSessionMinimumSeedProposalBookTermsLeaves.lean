import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSub
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsZero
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

def choice (f : Term n) (v : Bool → Term n) := choose f (v false) (v true)
def oriented (f a b g : Term n) := seq (choose f a b) (choose f b a) g

def either (f : Term n) (v : Bool → Term n)
    (p : ∀ b' : Bool, Proof Δ (proofAt P z (seq (orient b' a b) (orient b' b a) g) (v b'))) :
    Proof Δ (proofAt P z (oriented f a b g) (choice f v)) := by
  refine casesOf (zeroCases f) ?_ ?_
  · exact proofMap (mapTwo .nodeCode (Driver.chooseZero assumeEq _ _)
      (mapTwo .nodeCode (tagMap 8 (Driver.chooseZero assumeEq _ _)) (.refl _)))
      (Driver.chooseZero assumeEq _ _) (PRA.under _ (p false))
  · have m : ∀ a b : Term n, Proof (Formula.eq f (.unary .succ (.unary .pred f)) :: Δ)
        (.eq (choose f a b) b) := fun _ _ =>
      (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
    exact proofMap (mapTwo .nodeCode (m _ _) (mapTwo .nodeCode (tagMap 8 (m _ _)) (.refl _)))
      (m _ _) (PRA.under _ (p true))

def rewriteCtx (h : Proof Δ (.eq (graph (term s) (budget s) (rem s) (slot s)) a))
    (e : Proof Δ (.eq (term s) t))
    (p : Proof Δ (proofAt P z (oriented (flag s) a (rep t (slot s)) (base s)) v)) :
    Proof Δ (valid P z s v) :=
  proofMap (mapTwo .nodeCode (mapThree .ifZero (.refl _) h (repMap e (.refl _)))
    (mapTwo .nodeCode (tagMap 8 (mapThree .ifZero (.refl _) (repMap e (.refl _)) h)) (.refl _)))
    (.refl _) p

def original (s : Term n) := plus (arg s) (offset (budget s) (rem s))
def varNode (s : Term n) :=
  choice (flag s) (fun b => variableAt b (tagTerm 0 (arg s)) (slot s) (original s) (base s))
def zeroNode (s : Term n) := choice (flag s) (fun b => emptyAt b (slot s) (base s))

def varEq (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (.eq (graph (term s) (budget s) (rem s) (slot s))
      (.unary AuxCode.same (pair (slot s) (original s)))) := by
  refine slotCases h.conjRight.conjRight.conjRight.conjLeft ?_
  intro i lt e
  have a := PRA.under (Formula.eq (slot s) (.numeral i)) (shapeAt h t)
  exact (graphMap a (.refl _) (.refl _) e).eqTrans
    ((EvaluationAt.variableGraph i lt _ _ _).eqTrans (mapOne AuxCode.same (mapTwo .pairCode e.symmEq (.refl _))))

def formulaMap (A : F) (v : Nat → Term n) (η : Nat → Num → Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (Shape.code (ZF.push i v) η 0 A) (Shape.code (ZF.push j v) η 0 A)) :=
  (Shape.plugObject A v η i).symmEq.eqTrans
    ((mapTwo (Commute.targetRename instantiateIndex) (.refl _) e).eqTrans (Shape.plugObject A v η j))

def vacantMap (e : Proof Δ (.eq i j)) : Proof Δ (.eq (vacantAt i) (vacantAt j)) :=
  formulaMap (Aux.Rows.vacant 0) Term.numeral (realize trivialEnv) e

def emptyEq (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) :
    Proof Δ (.eq (graph (term s) (budget s) (rem s) (slot s)) (vacantAt (slot s))) := by
  refine slotCases h.conjRight.conjRight.conjRight.conjLeft ?_
  intro i lt e
  have a := PRA.under (Formula.eq (slot s) (.numeral i)) (shapeAt h t)
  have m := (graphMap a (.refl (budget s)) (.refl (rem s)) e).eqTrans
    (EvaluationAt.zeroGraph i lt _ _ _)
  rw [← emptyCode] at m
  -- The object argument can be changed under the literal code using its fixed syntax.
  exact m.eqTrans (vacantMap e.symmEq)

include S T in
def varCase (L : Library P) (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (valid P z s (varNode s)) := by
  have e := shapeAt h t
  have p := h.conjRight.conjRight.conjRight.conjRight
  have le := Bounds.variableBound (Bounds.transport (mapOne termArity e) h.conjLeft)
  have x := argGet p.conjRight le
  refine rewriteCtx (varEq h t) e (either _ _ ?_)
  intro b
  exact variableUse S T L b _ _ p.conjLeft (NumberLift.variableAt _) x

include S T in
def zeroCase (L : Library P) (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) :
    Proof Δ (valid P z s (zeroNode s)) := by
  have e := shapeAt h t
  have p := h.conjRight.conjRight.conjRight.conjRight
  have a := Bounds.literalBound (Bounds.transport (mapOne termArity e) h.conjLeft)
  refine rewriteCtx (emptyEq h t) (e.eqTrans (tagMap 1 a)) (either _ _ ?_)
  intro b
  exact emptyUse S T L b _ _ p.conjLeft

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
