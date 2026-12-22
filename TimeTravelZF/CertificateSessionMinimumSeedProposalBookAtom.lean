import TimeTravelZF.CertificateSessionMinimumSeedProposalBookPick
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)


open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)


namespace Shell
open Shape.Compare.Local (has)
open Shape.Compare
variable {c : Term n}


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Opening.Specialize (Support)
open NumberLift (fixed term)
open Terms (rep repFixed)
open Shape.Compare (number relation)
open Local (tail head pick)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (B : Books P)


open AddressCode (liftO)


open Terms (Machine Cases graph)
open BodyInduction (twice)
variable {M : Machine} (D : Cases P M)

def graphAt (x j : Term n) := graph x (BodyInduction.twice x) (BodyInduction.twice x) j
def matrix (q : Aux.Rows.Test) (x y : Term n) :=
  inner (graphAt x .one) (graphAt y .zero) (relation q .one .zero)

def matrixFixed (q : Aux.Rows.Test) (hx : Proof Δ (Bounds.inTerm k x))
    (hy : Proof Δ (Bounds.inTerm k y)) : Proof Δ (fixed (matrix q x y)) :=
  NumberLift.both (Terms.graphFixed _ _ hx (withinSelf _))
    (NumberLift.both (Terms.graphFixed _ _ hy (withinSelf _)) (relFixed q))

def half (rev : Bool) (x j : Term n) := pick rev (graphAt x j) (rep x j)
def otherHalf (rev : Bool) (x j : Term n) := pick rev (rep x j) (graphAt x j)
def runAt (M : Machine) (rev : Bool) (k x j g : Term n) :=
  Terms.run M x (.numeral rev.toNat) k j g

include D in
def oneTerm (rev : Bool) (z : Term n) (hx : Proof Δ (Bounds.inTerm k x))
    (hj : Proof Δ (Internal.lower .one j)) (cg : Proof Δ (canonical g))
    (rows : Proof Δ (Terms.args k (.numeral 2) g)) :
    Proof Δ (proofAt P z (cons (half rev x j) (cons (deny (otherHalf rev x j)) g))
      (runAt M rev k x j g)) := by
  have v := Terms.prove D z (.numeral rev.toNat) hx hj cg rows
  refine proofMap ?_ (.refl _) v
  cases rev
  · exact (mapTwo .nodeCode (zeroBranch _ _) (mapTwo .nodeCode
      (Elevate.tagMap 8 (zeroBranch _ _)) (.refl _))).symmEq
  · exact (mapTwo .nodeCode (succBranch _ _ _) (mapTwo .nodeCode
      (Elevate.tagMap 8 (succBranch _ _ _)) (.refl _))).symmEq

def atomTree (M : Machine) (rev : Bool) (q : Aux.Rows.Test) (k x y g : Term n) :=
  let h := twiceCtx g
  let a := graphAt x .one
  let b := graphAt y .zero
  let c := relation q .one .zero
  let l := runAt M rev k x .one h
  let r := runAt M rev k y .zero h
  let u := closeTree rev q x y h
  if rev then twoGive (matrix q x y) x y g
    (linkGive a b c (rep x .one) (rep y .zero) h l r u)
  else twoRead (matrix q x y) g
    (linkRead a b c (rep x .one) (rep y .zero) h l r u)

include S T B D in
def atomProof (rev : Bool) (q : Aux.Rows.Test) (z : Term n)
    (cg : Proof Δ (canonical g)) (rows : Proof Δ (Descent.rows k g))
    (hx : Proof Δ (Bounds.inTerm k x)) (hy : Proof Δ (Bounds.inTerm k y))
    (obj : Proof Δ (present g (side rev (ex (ex (matrix q x y))))))
    (num : Proof Δ (present g (side (!rev) (number q x y)))) :
    Proof Δ (proofAt P z g (atomTree M rev q k x y g)) := by
  have hx₀ := Terms.termFixed hx
  have hy₀ := Terms.termFixed hy
  have r := Terms.startArgs rows
  have ctx := (Object.liftCtx _).impElim ((Object.liftCtx _).impElim cg)
  have l := oneTerm D rev z hx (withinSelf .one) ctx r
  have t := oneTerm D rev z hy (fitOfGap (zeroAdd .one)) ctx r
  have c := close S T B rev q z ctx hx₀ hy₀ (carry _ _ _ _ (carry _ _ _ _ num))
  have f := matrixFixed q hx hy
  cases rev
  · exact readProof S cg f obj (read S l t c)
  · exact giveProof S T B cg f hx₀ hy₀ obj (give S l t c)

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
