import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsVariable
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookCompare
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsOps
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

def Available (P : Program 2) (b : Book) :=
  ∀ {n : Nat} {Δ : List (Formula n)} (z : Term n),
    Proof Δ (proofAt P z (cons (.numeral (Aux.Replay.Numeric.formulaCode b.bad)) .zero) (addr b))

def beginAt (b : Book) (g : Term n) :=
  let a := Term.numeral (n := n) (Aux.Replay.Numeric.formulaCode b.bad)
  keepTree (cons a .zero) (cons a g) (addr b)

def build (b : Book) (A : F) (g : Term n) (xs : List (Arg n)) :=
  chain A g Term.numeral trivialEnv (beginAt b g) xs

include S T in
def obtainBook {b : Book} (useB : Available P b) (A : F) (xs : List (Arg n))
    (e : b.bad = Shape.wrap A xs) (z : Term n) (cg : Proof Δ (canonical g)) (ok : allowed Δ xs) :
    Proof Δ (proofAt P z (cons (goalCode A Term.numeral trivialEnv xs) g) (build b A g xs)) := by
  have src := Descent.keep S (Opening.Specialize.singleton _ g) (useB (Δ := Δ) z)
  change Proof Δ (proofAt P z (cons (.numeral (Aux.Replay.Numeric.formulaCode b.bad)) g)
    (beginAt b g)) at src
  rw [e] at src
  exact Shape.certify S T A cg _ Shape.reg xs ok
    (proofMap (mapTwo .nodeCode (Shape.rootCode _) (.refl _)) (.refl _) src)

structure Library (P : Program 2) where
  books : Books P
  read : Available P variableRead
  give : Available P variableGive

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
