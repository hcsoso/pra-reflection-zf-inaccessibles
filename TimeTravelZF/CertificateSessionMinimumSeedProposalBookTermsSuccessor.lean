import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSubParts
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

open ValueProgram (graphs)
open EvaluationAt (literal)
open Aux.Rows (successor)
open Inaccessible.Induction
def nextTerm (t : Term n) := tagTerm 2 t
def succAt (j : Term n) := Shape.code (ZF.push j (Shape.firstSlot .zero)) (realize trivialEnv) 0 (successor 0 1)
def succResult (flag : Bool) (t j : Term n) :=
  let a := succAt j
  let b := rep (nextTerm t) j
  targetJoin (targetJoin (rep t .zero) (orient flag a b)) (deny (orient flag b a))
def succBody (flag : Bool) :=
  let a := successor 0 1
  let b := represents (.succ (.var 0)) 0
  F.conj (.conj (represents (.var 0) 1) (if flag then b else a)) (.neg (if flag then a else b))
def succIndex (flag : Bool) : Idx := if flag then ⟨3,by decide⟩ else ⟨2,by decide⟩
def succTree (flag : Bool) (t j g : Term n) :=
  recipe (succIndex flag) (succBody flag) g [.number t,.object .zero,.object j]

theorem succCode (j : Nat) : succAt (.numeral (j+1)) = literal (n := n) (graphs.succ j) := by
  let σ := ZF.push (j+1) (ZF.push 0 id)
  have h := Shape.rename (successor 0 1) σ (Term.numeral : Nat → Term n) (realize trivialEnv) 0
  rw [Transfer.renSucc] at h
  unfold succAt
  rw [← show (Term.numeral : Nat → Term n) ∘ σ = ZF.push (.numeral (j+1)) (Shape.firstSlot .zero) from by
    funext i; match i with | 0 | 1 | _+2 => rfl, ← h]
  change Shape.code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (graphs.succ j))) =
    Shape.code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (graphs.succ j)))
  rw [Shape.embedEq,Shape.embedEq]

def succMap (h : Proof Δ (.eq i j)) : Proof Δ (.eq (succAt i) (succAt j)) :=
  formulaMap _ _ _ h

theorem succChange (η : Nat → Num → Term n) (j : Term n) :
    succAt j = Shape.code (ZF.push j (Shape.firstSlot .zero)) η 0 (successor 0 1) := by
  change Shape.code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (ZF.Omega.successor 1 0))) =
    Shape.code _ _ _ (F.embed (ZF.Bisimulation.templates.translate (ZF.Omega.successor 1 0)))
  rw [Shape.embedEq,Shape.embedEq]

include S T in
def succProof (L : Library P) (flag : Bool) (j z : Term n) (cg : Proof Δ (canonical g))
    (ht : Proof Δ (NumberLift.term t)) :
    Proof Δ (proofAt P z (cons (succResult flag t j) g) (succTree flag t j g)) := by
  have e : (entry (succIndex flag)).bad =
      Shape.wrap (succBody flag) [Arg.number t,.object .zero,.object j] := by cases flag <;> rfl
  have h := derive S T L.books _ _ _ e z cg ⟨ht,()⟩
  let v := ZF.push j (Shape.firstSlot .zero)
  let η := realize (ZF.push t trivialEnv)
  have q := zeroRead (Shape.addReg Shape.reg ht) 0
  have a := (repMap q.symmEq (.refl .zero)).eqTrans (repAt (.var 0) 1 v η 0)
  have b := (repMap (tagMap 2 q.symmEq) (.refl j)).eqTrans (repAt (.succ (.var 0)) 0 v η 0)
  have c : Proof Δ (.eq (succAt j) (Shape.code v η 0 (successor 0 1))) := by
    rw [succChange η j]
    exact .refl _
  refine proofMap (mapTwo .nodeCode ?_ (.refl _)) (.refl _) h
  cases flag
  · exact joinMap 9 (joinMap 9 a c) (tagMap 8 b)
  · exact joinMap 9 (joinMap 9 a b) (tagMap 8 c)

def succApply (flag : Bool) (t j g : Term n) :=
  let a := succAt j
  let b := rep (nextTerm t) j
  triple (rep t .zero) (orient flag a b) (orient flag b a) g (succTree flag t j g)

include S T in
def succUse (L : Library P) (flag : Bool) (z : Term n) (cg : Proof Δ (canonical g))
    (ht : Proof Δ (NumberLift.term t)) (ha : Proof Δ (live (rep t .zero) g))
    (hb : Proof Δ (live (orient flag (succAt j) (rep (nextTerm t) j)) g))
    (hc : Proof Δ (live (deny (orient flag (rep (nextTerm t) j) (succAt j))) g)) :
    Proof Δ (proofAt P z g (succApply flag t j g)) :=
  resolve S (succProof S T L flag j z cg ht) ha hb hc

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
