import TimeTravelZF.CertificateSessionMinimumSeedProposalBookChoose
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsBinary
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

open AddressCode (liftO)
open NumberLift (fixed pairCtx)
open Shell (liftCons)

def readTree (t j a g v : Term n) := Shell.singleTree a (cons (deny (rep t j)) g) v

include S in
def carryRead (ht : Proof Δ (NumberLift.term t)) (ha : Proof Δ (fixed a))
    (cg : Proof Δ (canonical g))
    (child : Proof Δ (proofAt P z (seq a (rep t (.unary .succ j)) (liftO g)) v)) :
    Proof Δ (proofAt P z (seq (tagTerm 10 a) (rep t j) g) (readTree t j a g v)) := by
  have e := (liftCons (Δ := Δ) (deny (rep t j)) g).eqTrans
    (mapTwo .nodeCode ((Shell.raisedNeg _).eqTrans (tagMap 8 (liftRep ht j))) (.refl _))
  exact Shell.single S (pairCtx (NumberLift.neg (repFixed ht _)) cg) ha
    (proofMap (mapTwo .nodeCode (.refl _) e) (.refl _) child)

def giveTree (x t j a g v : Term n) :=
  let h := seq (rep t j) (tagTerm 10 a) g
  let before := seq (rep t (.unary .succ j)) a (cons (rep x .zero) (liftO g))
  let after := cons (deny a) (cons (rep x .zero) (liftO h))
  Shell.chooseTree x a h (keepTree before after v)

include S T in
def carryGive (L : Library P) (hx : Proof Δ (NumberLift.term x))
    (ht : Proof Δ (NumberLift.term t)) (ha : Proof Δ (fixed a)) (cg : Proof Δ (canonical g))
    (child : Proof Δ (proofAt P z (seq (rep t (.unary .succ j)) a (cons (rep x .zero) (liftO g))) v)) :
    Proof Δ (proofAt P z (seq (rep t j) (tagTerm 10 a) g) (giveTree x t j a g v)) := by
  let b := deny (tagTerm 10 a)
  have e := (liftCons (Δ := Δ) (rep t j) (cons b g)).eqTrans
    (mapTwo .nodeCode (liftRep ht j) (liftCons b g))
  refine Shell.choose S T L.books (seqOk cg (repFixed ht j) (NumberLift.obj ha)) hx ha
    (presentTail _ (presentHead _ _)) (Descent.keep S ?_ child)
  refine (mapTwo Lists.included (.refl _) (Opening.Cmap
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) e)))).eqTrans ?_
  shelf_sub

def up (cg : Proof Δ (canonical g)) : Proof Δ (canonical (liftO g)) := (Object.liftCtx _).impElim cg
def liftedRow (ht : Proof Δ (NumberLift.term t)) (j g : Term n) :
    Proof Δ (.eq (liftO (cons (rep t j) g)) (cons (rep t (.unary .succ j)) (liftO g))) :=
  (liftCons _ _).eqTrans (mapTwo .nodeCode (liftRep ht _) (.refl _))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
