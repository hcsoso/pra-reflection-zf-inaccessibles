import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsPair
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

theorem orientSub (σ : Fin n → Term m) (f : Bool) (a b : Term n) :
    (orient f a b).subst σ = orient f (a.subst σ) (b.subst σ) := by cases f <;> rfl

theorem seqSub (σ : Fin n → Term m) (a b g : Term n) :
    (seq a b g).subst σ = seq (a.subst σ) (b.subst σ) (g.subst σ) := by
  simp only [seq,cons,deny,Term.subst_binary,numberSubst]

theorem variableAtSub (σ : Fin n → Term m) (b : Bool) (t x y g : Term n) :
    (variableAt b t x y g).subst σ = variableAt b (t.subst σ) (x.subst σ) (y.subst σ) (g.subst σ) := by
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,variableAt,tripleSub,varTreeSub,seqSub,repSub,pair,Term.subst_unary,Term.subst_binary]

theorem emptyAtSub (σ : Fin n → Term m) (b : Bool) (x g : Term n) :
    (emptyAt b x g).subst σ = emptyAt b (x.subst σ) (g.subst σ) := by
  simp only [emptyAt,pairCutSub,emptyTreeSub,seqSub,orientSub,repSub,vacantSub,zeroTerm,tagTerm,Term.subst_binary,Term.subst_zero,numberSubst]

theorem succAtSub (σ : Fin n → Term m) (x : Term n) :
    (succAt x).subst σ = succAt (x.subst σ) := by
  simp only [succAt,codeSub,Shape.firstSlot,pushSub,trivialSub,numeralSub,Term.subst_zero]

theorem binaryAtSub (σ : Fin n → Term m) (k : Nat) (x : Term n) :
    (binaryAt k x).subst σ = binaryAt k (x.subst σ) := by
  simp only [binaryAt,binarySlots,codeSub,Shape.firstSlot,pushSub,trivialSub,numeralSub,Term.subst_zero,Term.subst_one]

theorem succTreeSub (σ : Fin n → Term m) (b : Bool) (t j g : Term n) :
    (succTree b t j g).subst σ = succTree b (t.subst σ) (j.subst σ) (g.subst σ) := by
  simp only [succTree,recipeSub,List.map_cons,List.map_nil,argSubst,Term.subst_zero]

theorem binaryTreeSub (σ : Fin n → Term m) (k : Nat) (b : Bool) (x y j g : Term n) :
    (binaryTree k b x y j g).subst σ = binaryTree k b (x.subst σ) (y.subst σ) (j.subst σ) (g.subst σ) := by
  simp only [binaryTree,binaryArgs,recipeSub,List.map_cons,List.map_nil,argSubst,Term.subst_zero,Term.subst_one]

theorem fourSub (σ : Fin n → Term m) (a b c d g v : Term n) :
    (four a b c d g v).subst σ = four (a.subst σ) (b.subst σ) (c.subst σ) (d.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [four,cutSub,combineSub,positiveSub,negativeSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

theorem succApplySub (σ : Fin n → Term m) (b : Bool) (t j g : Term n) :
    (succApply b t j g).subst σ = succApply b (t.subst σ) (j.subst σ) (g.subst σ) := by
  simp only [succApply,tripleSub,succTreeSub,orientSub,repSub,succAtSub,nextTerm,tagTerm,Term.subst_binary,Term.subst_zero,numberSubst]

theorem binaryApplySub (σ : Fin n → Term m) (k : Nat) (b : Bool) (x y j g : Term n) :
    (binaryApply k b x y j g).subst σ = binaryApply k b (x.subst σ) (y.subst σ) (j.subst σ) (g.subst σ) := by
  simp only [binaryApply,fourSub,binaryTreeSub,orientSub,repSub,binaryAtSub,binaryTerm,joinCode,tagTerm,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
