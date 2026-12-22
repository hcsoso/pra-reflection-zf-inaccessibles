import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsUnary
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

def two (j : Term n) := Term.unary .succ (.unary .succ j)
def ex2 (a : Term n) := tagTerm 10 (tagTerm 10 a)
def twiceUp (g : Term n) := liftO (liftO g)
def binaryInner (k : Nat) (j a b : Term n) := Shell.inner a b (binaryAt k (two j))

def binaryReadTree (k : Nat) (x y j a b g l r : Term n) :=
  let t := binaryTerm k x y
  let i := two j
  let c := binaryAt k i
  let body := Shell.inner a b c
  let p := rep x .one
  let q := rep y .zero
  let U := twiceUp g
  let H := cons (deny (rep t i)) U
  let u := binaryApply k false x y i (cons p (cons q (cons c H)))
  readTree t j (tagTerm 10 body) g (readTree t (.unary .succ j) body (liftO g)
    (Shell.linkRead a b c p q H
      (keepTree (seq a p U) (seq a p H) l)
      (keepTree (seq b q U) (seq b q H) r) u))

def binaryGiveTree (k : Nat) (x y j a b g l r : Term n) :=
  let t := binaryTerm k x y
  let i := two j
  let c := binaryAt k i
  let body := Shell.inner a b c
  let p := rep x .one
  let q := rep y .zero
  let U := twiceUp g
  let H := cons (rep t i) U
  let u := binaryApply k true x y i (cons p (cons q (cons (deny c) H)))
  giveTree x t j (tagTerm 10 body) g
    (giveTree y t (.unary .succ j) body (cons (rep x .zero) (liftO g))
      (keepTree (cons (deny body) (cons p (cons q H))) (seq (rep t i) body (cons q (cons p U)))
        (Shell.linkGive a b c p q H
          (keepTree (seq p a U) (seq p a H) l)
          (keepTree (seq q b U) (seq q b H) r) u)))

def fixedBinary (k : Nat) (j : Term n) : Proof Δ (fixed (binaryAt k j)) :=
  Shape.fixed _ _ _ _ (Shape.regular Shape.reg)
def regularBinary (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (hx : Proof Δ (NumberLift.term x))
    (hy : Proof Δ (NumberLift.term y)) : Proof Δ (NumberLift.term (binaryTerm k x y)) := by
  match k with
  | 3 => exact NumberLift.plus hx hy
  | 4 => exact NumberLift.times hx hy
  | 0 | 1 | 2 | _+5 => omega

include S T in
def binaryRead (L : Library P) (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (j : Term n)
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (ha : Proof Δ (fixed a)) (hb : Proof Δ (fixed b)) (cg : Proof Δ (canonical g))
    (l : Proof Δ (proofAt P z (seq a (rep x .one) (twiceUp g)) v))
    (r : Proof Δ (proofAt P z (seq b (rep y .zero) (twiceUp g)) w)) :
    Proof Δ (proofAt P z (seq (ex2 (binaryInner k j a b)) (rep (binaryTerm k x y) j) g)
      (binaryReadTree k x y j a b g v w)) := by
  have ht := regularBinary k lo hi hx hy
  have hc := fixedBinary (Δ := Δ) k (two j)
  have body := NumberLift.both ha (NumberLift.both hb hc)
  have ch := pairCtx (NumberLift.neg (repFixed ht (two j))) (up (up cg))
  have cu := pairCtx (repFixed hx .one) (pairCtx (repFixed hy .zero) (pairCtx hc ch))
  have u := binaryUse (j := two j) S T L k lo hi false z cu hx hy (oneLive _ _) (moreLive _ (oneLive _ _))
    (moreLive _ (moreLive _ (oneLive _ _))) (moreLive _ (moreLive _ (moreLive _ (oneLive _ _))))
  refine carryRead S ht (NumberLift.obj body) cg (carryRead S ht body (up cg)
    (Shell.read S (Descent.keep S ?_ l) (Descent.keep S ?_ r) u))
  all_goals shelf_sub

include S T in
def binaryGive (L : Library P) (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (j : Term n)
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (ha : Proof Δ (fixed a)) (hb : Proof Δ (fixed b)) (cg : Proof Δ (canonical g))
    (l : Proof Δ (proofAt P z (seq (rep x .one) a (twiceUp g)) v))
    (r : Proof Δ (proofAt P z (seq (rep y .zero) b (twiceUp g)) w)) :
    Proof Δ (proofAt P z (seq (rep (binaryTerm k x y) j) (ex2 (binaryInner k j a b)) g)
      (binaryGiveTree k x y j a b g v w)) := by
  have ht := regularBinary k lo hi hx hy
  have hc := fixedBinary (Δ := Δ) k (two j)
  have body := NumberLift.both ha (NumberLift.both hb hc)
  have ch := pairCtx (repFixed ht (two j)) (up (up cg))
  have cu := pairCtx (repFixed hx .one) (pairCtx (repFixed hy .zero) (pairCtx (NumberLift.neg hc) ch))
  have u := binaryUse (j := two j) S T L k lo hi true z cu hx hy (oneLive _ _) (moreLive _ (oneLive _ _))
    (moreLive _ (moreLive _ (moreLive _ (oneLive _ _)))) (moreLive _ (moreLive _ (oneLive _ _)))

  have e := liftedRow hx .zero (liftO g)
  refine carryGive S T L hx ht (NumberLift.obj body) cg
    (carryGive S T L hy ht body (pairCtx (repFixed hx .zero) (up cg))
      (proofMap (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
        (mapTwo .nodeCode (.refl _) e))) (.refl _)
        (Descent.keep S ?_ (Shell.give S (Descent.keep S ?_ l) (Descent.keep S ?_ r) u))))
  all_goals shelf_sub

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
