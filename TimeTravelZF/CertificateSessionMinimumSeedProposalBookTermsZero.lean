import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsFixed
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

open TreeScan.Rename (shapeTerm)
open Aux.F (embed)
open Aux.Rows (vacant)
open EvaluationAt (literal)
open ValueProgram (graphs)

def zeroTerm : Term n := tagTerm 1 .zero
def emptyBody (flag : Bool) :=
  let a := vacant 0
  let b := represents .zero 0
  F.conj (if flag then b else a) (.neg (if flag then a else b))

def emptyIndex (flag : Bool) : Idx := if flag then ⟨1,by decide⟩ else ⟨0,by decide⟩
def emptyTree (flag : Bool) (x g : Term n) :=
  recipe (emptyIndex flag) (emptyBody flag) g [.object x]

theorem renameVacant (σ : Nat → Nat) (j : Nat) : (vacant j).rename σ = vacant (σ j) := by
  simp only [vacant,F.all,F.rename,Aux.Agreement.renameBelongs]
  rfl

theorem emptyCode (j : Nat) :
    Shape.code (Shape.firstSlot (.numeral j)) (realize trivialEnv) 0 (vacant 0) =
      literal (n := n) (graphs.zero j) := by
  let σ := ZF.push j id
  have h := Shape.rename (vacant 0) σ (Term.numeral : Nat → Term n) (realize trivialEnv) 0
  rw [renameVacant] at h
  change Shape.code _ _ _ _ = Shape.code Term.numeral Shape.literal 0 (vacant (σ 0))
  rw [← show (Term.numeral : Nat → Term n) ∘ σ = Shape.firstSlot (.numeral j) from by
    funext i; cases i <;> rfl, ← h]
  change Shape.code _ _ _ (embed (ZF.Bisimulation.templates.translate (graphs.zero j))) =
    Shape.code _ _ _ (embed (ZF.Bisimulation.templates.translate (graphs.zero j)))
  rw [Shape.embedEq,Shape.embedEq]

def vacantAt (x : Term n) := Shape.code (Shape.firstSlot x) (realize trivialEnv) 0 (vacant 0)
def orient (flag : Bool) (a b : Term n) := if flag then b else a
def emptyResult (flag : Bool) (x : Term n) :=
  let a := vacantAt x
  let b := rep zeroTerm x
  targetJoin (orient flag a b) (deny (orient flag b a))

include S T in
def emptyProof (L : Library P) (flag : Bool) (x z : Term n) (cg : Proof Δ (canonical g)) :
    Proof Δ (proofAt P z (cons (emptyResult flag x) g) (emptyTree flag x g)) := by
  have e : (entry (emptyIndex flag)).bad = Shape.wrap (emptyBody flag) [Arg.object x] := by
    cases flag <;> rfl
  have h := derive S T L.books _ _ _ e z cg ()
  have b := repAt (Δ := Δ) .zero 0 (Shape.firstSlot x) (realize trivialEnv) 0
  refine proofMap (mapTwo .nodeCode ?_ (.refl _)) (.refl _) h
  cases flag
  · exact joinMap 9 (.refl _) (tagMap 8 b)
  · exact joinMap 9 b (.refl _)

def pairCut (a b g v : Term n) :=
  cutTree (targetJoin a (deny b)) g v (combine a (deny b) g (positive a g) (negative b g))

include S in
def paired (book : Proof Δ (proofAt P z (cons (targetJoin a (deny b)) g) v))
    (ha : Proof Δ (live a g)) (hb : Proof Δ (live (deny b) g)) :
    Proof Δ (proofAt P z g (pairCut a b g v)) :=
  finish S book (join S (affirm S z ha) (dissent S z hb))

def emptyAt (flag : Bool) (x g : Term n) :=
  let a := orient flag (vacantAt x) (rep zeroTerm x)
  let b := orient flag (rep zeroTerm x) (vacantAt x)
  let h := seq a b g
  pairCut a b h (emptyTree flag x h)

def orientFixed (flag : Bool) (ha : Proof Δ (NumberLift.fixed a)) (hb : Proof Δ (NumberLift.fixed b)) :
    Proof Δ (NumberLift.fixed (orient flag a b)) := by
  cases flag
  · exact ha
  · exact hb

include S T in
def emptyUse (L : Library P) (flag : Bool) (x z : Term n) (cg : Proof Δ (canonical g)) :
    let a := orient flag (vacantAt x) (rep zeroTerm x)
    let b := orient flag (rep zeroTerm x) (vacantAt x)
    Proof Δ (proofAt P z (seq a b g) (emptyAt flag x g)) := by
  have a := Shape.fixed (Δ := Δ) (vacant 0) (Shape.firstSlot x) (realize trivialEnv) 0
    (Shape.regular Shape.reg)
  have b := repFixed (NumberLift.zeroAt (Δ := Δ) .zero) x
  have c := seqOk cg (orientFixed flag a b) (orientFixed flag b a)
  exact paired S (emptyProof S T L flag x z c) (oneLive _ _) (moreLive _ (oneLive _ _))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
