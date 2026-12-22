import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeEmbed
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsProve
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Shape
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

def sameCode (v : Nat → Term n) (η : Nat → Aux.Num → Term n) (d i j : Nat) :
    Proof Δ (.eq (code v η d (Aux.sameAt i j)) (.unary AuxCode.same (pair (v i) (v j)))) :=
  (Shape.rendered (.eq i j) v η d).symmEq.eqTrans (Terms.sameRaw _ _)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Shape
