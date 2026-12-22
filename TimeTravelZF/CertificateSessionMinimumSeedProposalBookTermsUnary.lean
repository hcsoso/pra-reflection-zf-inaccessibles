import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsCarry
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

open Shape.Compare.Local (head tail noPair)

def succReadTree (x j a g v : Term n) :=
  let t := nextTerm x
  let i := Term.unary .succ j
  let r := rep x .zero
  let b := succAt i
  let c := targetJoin a b
  let H := seq c (rep t i) (liftO g)
  let U := cons a (cons b H)
  readTree t j c g (AddressCode.unpack a b H
    (cutTree r U (succApply false x i (cons r U))
      (keepTree (seq a r (liftO g)) (cons (deny r) U) v)))

def succGiveTree (x j a g v : Term n) :=
  let t := nextTerm x
  let i := Term.unary .succ j
  let r := rep x .zero
  let b := succAt i
  let c := targetJoin a b
  let H := seq (rep t i) c (cons r (liftO g))
  giveTree x t j c g (Descend.fork a b H
    (keepTree (seq r a (liftO g)) (cons (deny a) H) v)
    (succApply true x i (cons (deny b) H)))

def fixedSucc (j : Term n) : Proof Δ (fixed (succAt j)) :=
  Shape.fixed _ _ _ _ (Shape.regular Shape.reg)

include S T in
def succRead (L : Library P) (j : Term n) (hx : Proof Δ (NumberLift.term x))
    (ha : Proof Δ (fixed a)) (cg : Proof Δ (canonical g))
    (child : Proof Δ (proofAt P z (seq a (rep x .zero) (liftO g)) v)) :
    Proof Δ (proofAt P z (seq (tagTerm 10 (targetJoin a (succAt (.unary .succ j))))
      (rep (nextTerm x) j) g) (succReadTree x j a g v)) := by
  let i := Term.unary .succ j
  have hb := fixedSucc (Δ := Δ) i
  have fc := NumberLift.both ha hb
  have ht := NumberLift.next hx
  have ch := seqOk (up cg) fc (repFixed ht i)
  have cu := pairCtx ha (pairCtx hb ch)
  refine carryRead S ht fc cg (Descent.unpack S
    (memTransport (.refl _) (Opening.both _ _).symmEq (oneLive _ _))
    (Descent.cut S (succUse S T L false z (pairCtx (repFixed hx .zero) cu) hx
      (oneLive _ _) (moreLive _ (moreLive _ (oneLive _ _)))
      (moreLive _ (moreLive _ (moreLive _ (moreLive _ (oneLive _ _)))))) (Descent.keep S ?_ child)))
  shelf_sub

include S T in
def succGive (L : Library P) (j : Term n) (hx : Proof Δ (NumberLift.term x))
    (ha : Proof Δ (fixed a)) (cg : Proof Δ (canonical g))
    (child : Proof Δ (proofAt P z (seq (rep x .zero) a (liftO g)) v)) :
    Proof Δ (proofAt P z (seq (rep (nextTerm x) j)
      (tagTerm 10 (targetJoin a (succAt (.unary .succ j)))) g) (succGiveTree x j a g v)) := by
  let i := Term.unary .succ j
  have hb := fixedSucc (Δ := Δ) i
  have fc := NumberLift.both ha hb
  have ht := NumberLift.next hx
  have ch := seqOk (pairCtx (repFixed hx .zero) (up cg)) (repFixed ht i) fc
  refine carryGive S T L hx ht fc cg (Descent.fork S (noPair (moreLive _ (oneLive _ _)))
    (Descent.keep S ?_ child)
    (succUse S T L true z (pairCtx (NumberLift.neg hb) ch) hx
      (moreLive _ (moreLive _ (moreLive _ (oneLive _ _))))
      (moreLive _ (oneLive _ _)) (oneLive _ _)))
  shelf_sub

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
