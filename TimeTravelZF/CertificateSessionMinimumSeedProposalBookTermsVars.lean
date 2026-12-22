import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsAvailable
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

def varBook (flag : Bool) := if flag then variableGive else variableRead
def varBody (flag : Bool) :=
  let y := represents (.var 0) 1
  let x := represents (.var 0) 0
  let e := Aux.sameAt 0 1
  F.conj (.conj y (if flag then x else e)) (.neg (if flag then e else x))
def varArgs (t x y : Term n) : List (Arg n) := [.number t,.object y,.object x]
def varTree (flag : Bool) (t x y g : Term n) := build (varBook flag) (varBody flag) g (varArgs t x y)
def varResult (flag : Bool) (t x y : Term n) :=
  let e := Term.unary AuxCode.same (pair x y)
  targetJoin (targetJoin (rep t y) (if flag then rep t x else e)) (deny (if flag then e else rep t x))

include S T in
def varProof (L : Library P) (flag : Bool) (x y z : Term n) (cg : Proof Δ (canonical g))
    (ht : Proof Δ (NumberLift.term t)) :
    Proof Δ (proofAt P z (cons (varResult flag t x y) g) (varTree flag t x y g)) := by
  have av : Available P (varBook flag) := by
    cases flag
    · exact L.read
    · exact L.give
  have e : (varBook flag).bad = Shape.wrap (varBody flag) (varArgs t x y) := by cases flag <;> rfl
  have h := obtainBook S T av _ _ e z cg ⟨ht,()⟩
  let v := ZF.push x (Shape.firstSlot y)
  let η := realize (ZF.push t trivialEnv)
  have q := zeroRead (Shape.addReg Shape.reg ht) 0
  have a := (repMap q.symmEq (.refl y)).eqTrans (repAt (.var 0) 1 v η 0)
  have b := (repMap q.symmEq (.refl x)).eqTrans (repAt (.var 0) 0 v η 0)
  have c := (Shape.sameCode (Δ := Δ) v η 0 0 1).symmEq
  refine proofMap (mapTwo .nodeCode ?_ (.refl _)) (.refl _) h
  cases flag
  · exact joinMap 9 (joinMap 9 a c) (tagMap 8 b)
  · exact joinMap 9 (joinMap 9 a b) (tagMap 8 c)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
