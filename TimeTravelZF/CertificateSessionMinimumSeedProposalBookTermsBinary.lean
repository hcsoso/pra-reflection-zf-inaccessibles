import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSuccessor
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

open EvaluationAt (literal)
open Aux.Trace (Op)
open Inaccessible.Induction

def operation (k : Nat) : Op := if k = 3 then .plus else .times
def binaryTerm (k : Nat) (x y : Term n) := joinCode k x y
def binarySlots (j : Term n) := ZF.push j (ZF.push .zero (Shape.firstSlot .one))
def binaryAt (k : Nat) (j : Term n) := Shape.code (binarySlots j) (realize trivialEnv) 0
  (Transfer.operation (operation k))
def binaryResult (k : Nat) (flag : Bool) (x y j : Term n) :=
  let a := binaryAt k j
  let b := rep (binaryTerm k x y) j
  targetJoin (rep x .one) (targetJoin (rep y .zero)
    (targetJoin (orient flag a b) (deny (orient flag b a))))
def binaryBody (k : Nat) (flag : Bool) :=
  let a := Transfer.operation (operation k)
  let b := Transfer.result (operation k)
  F.conj (represents (.var 1) 2) (.conj (represents (.var 0) 1)
    (.conj (if flag then b else a) (.neg (if flag then a else b))))
def binaryIndex (k : Nat) (flag : Bool) : Idx :=
  if k = 3 then if flag then ⟨10,by decide⟩ else ⟨9,by decide⟩
  else if flag then ⟨12,by decide⟩ else ⟨11,by decide⟩
def binaryArgs (x y j : Term n) : List (Arg n) :=
  [.number x,.number y,.object .one,.object .zero,.object j]
def binaryTree (k : Nat) (flag : Bool) (x y j g : Term n) :=
  recipe (binaryIndex k flag) (binaryBody k flag) g (binaryArgs x y j)

theorem binaryCode (k j : Nat) : binaryAt k (.numeral (j+2)) =
    literal (n := n) (EvaluationAt.operation k j) := by
  let σ := ZF.push (j+2) (ZF.push 0 (ZF.push 1 id))
  have h := Shape.rename ((operation k).rel.test 2 1 0) σ (Term.numeral : Nat → Term n)
    (realize trivialEnv) 0
  rw [Aux.Trace.Relation.renameTest] at h
  unfold binaryAt Transfer.operation
  rw [← show (Term.numeral : Nat → Term n) ∘ σ = binarySlots (.numeral (j+2)) from by
    funext i; match i with | 0 | 1 | 2 | _+3 => rfl, ← h]
  unfold literal Aux.Trace.Relation.test
  rw [Shape.embedEq,Shape.embedEq]
  unfold EvaluationAt.operation operation
  split <;> rfl

def binaryMap (k : Nat) (h : Proof Δ (.eq i j)) : Proof Δ (.eq (binaryAt k i) (binaryAt k j)) :=
  formulaMap _ _ _ h

theorem binaryChange (k : Nat) (η : Nat → Num → Term n) (j : Term n) :
    binaryAt k j = Shape.code (binarySlots j) η 0 (Transfer.operation (operation k)) := by
  unfold binaryAt Transfer.operation Aux.Trace.Relation.test
  rw [Shape.embedEq,Shape.embedEq]

theorem binaryMatches (k : Nat) (flag : Bool) (x y j : Term n) :
    (entry (binaryIndex k flag)).bad = Shape.wrap (binaryBody k flag) (binaryArgs x y j) := by
  unfold binaryIndex binaryBody operation
  split <;> cases flag <;> rfl

def resultEq (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (j : Term n) {ρ : Nat → Term n} (h : Shape.Regular Δ ρ) :
    Proof Δ (.eq (rep (binaryTerm k (ρ 1) (ρ 0)) j)
      (Shape.code (binarySlots j) (realize ρ) 0 (Transfer.result (operation k)))) := by
  have q := repMap (joinMap k (zeroRead h 1).symmEq (zeroRead h 0).symmEq) (.refl j)
  refine q.eqTrans ?_
  match k with
  | 3 => exact repAt (.add (.var 1) (.var 0)) 0 (binarySlots j) (realize ρ) 0
  | 4 => exact repAt (.mul (.var 1) (.var 0)) 0 (binarySlots j) (realize ρ) 0
  | 0 | 1 | 2 | _+5 => omega

include S T in
def binaryProof (L : Library P) (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (flag : Bool) (j z : Term n)
    (cg : Proof Δ (canonical g)) (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y)) :
    Proof Δ (proofAt P z (cons (binaryResult k flag x y j) g) (binaryTree k flag x y j g)) := by
  have h := derive S T L.books _ _ _ (binaryMatches k flag x y j) z cg ⟨hx,hy,()⟩
  let v := binarySlots j
  let η := realize (ZF.push y (ZF.push x trivialEnv))
  have reg := Shape.addReg (Shape.addReg Shape.reg hx) hy
  have a := (repMap (zeroRead reg 1).symmEq (.refl .one)).eqTrans (repAt (.var 1) 2 v η 0)
  have b := (repMap (zeroRead reg 0).symmEq (.refl .zero)).eqTrans (repAt (.var 0) 1 v η 0)
  have c : Proof Δ (.eq (binaryAt k j) (Shape.code v η 0 (Transfer.operation (operation k)))) := by
    rw [binaryChange k η j]
    exact .refl _
  have d := resultEq k lo hi j reg
  refine proofMap (mapTwo .nodeCode ?_ (.refl _)) (.refl _) h
  cases flag
  · exact joinMap 9 a (joinMap 9 b (joinMap 9 c (tagMap 8 d)))
  · exact joinMap 9 a (joinMap 9 b (joinMap 9 d (tagMap 8 c)))

def four (a b c d g v : Term n) :=
  let q := targetJoin c (deny d)
  let r := targetJoin b q
  cutTree (targetJoin a r) g v (combine a r g (positive a g)
    (combine b q g (positive b g) (combine c (deny d) g (positive c g) (negative d g))))

def binaryApply (k : Nat) (flag : Bool) (x y j g : Term n) :=
  let a := binaryAt k j
  let b := rep (binaryTerm k x y) j
  four (rep x .one) (rep y .zero) (orient flag a b) (orient flag b a) g (binaryTree k flag x y j g)

include S T in
def binaryUse (L : Library P) (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (flag : Bool) (z : Term n)
    (cg : Proof Δ (canonical g)) (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (ha : Proof Δ (live (rep x .one) g)) (hb : Proof Δ (live (rep y .zero) g))
    (hc : Proof Δ (live (orient flag (binaryAt k j) (rep (binaryTerm k x y) j)) g))
    (hd : Proof Δ (live (deny (orient flag (rep (binaryTerm k x y) j) (binaryAt k j))) g)) :
    Proof Δ (proofAt P z g (binaryApply k flag x y j g)) :=
  finish S (binaryProof S T L k lo hi flag j z cg hx hy)
    (join S (affirm S z ha) (join S (affirm S z hb) (join S (affirm S z hc) (dissent S z hd))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
