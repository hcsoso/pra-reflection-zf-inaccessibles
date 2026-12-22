import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupFacts
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Embed
open TreeScan
open ZF.Bisimulation
open Inaccessible

variable {P : Program 2}

def fixed (C : Closed P) (z : Term n) (v : TreeScan.Rename.Slots n) :
    (A : ZF.Formula) → Proof Δ (holds P z (TreeScan.Rename.shapeTerm 0 v A))
  | .eq i j => C.eq z (v i) (v j)
  | .mem i j => C.mem z (v i) (v j)
  | .neg a => C.neg (fixed C z v a)
  | .conj a b => C.conj (fixed C z v a) (fixed C z v b)
  | .ex a => C.ex (fixed C z (TreeScan.Rename.extend v) a)

def imageP (P : Program 2) :=
  P.apply₂ (.proj 0 : Program 2) ((Source.translate templates).apply₁ (.proj 1))

def imageEq (P : Program 2) (z x : Term n) :
    Proof Δ (.eq (.binary (imageP P) z x) (.binary P z (Pure.image x))) :=
  binaryComp P _ _ (slots z x) (.equation (.proj 0 _))
    (unaryComp (Source.translate templates) _ _ (.equation (.proj 1 _)))

def imageRead (h : Proof Δ (holds (imageP P) z x)) : Proof Δ (holds P z (Pure.image x)) :=
  (imageEq _ _ _).symmEq.eqTrans h

def write (e : Proof Δ (.eq (Pure.image x) y)) (h : Proof Δ (holds P z y)) :
    Proof Δ (holds (imageP P) z x) :=
  (imageEq _ _ _).eqTrans (BodyInduction.move e h)

def image (C : Closed P) : Closed (imageP P) where
  eq z x y := write (Pure.imageAtom 0 (by decide) x y) (fixed C z _ _)
  mem z x y := write (Pure.imageAtom 1 (by decide) x y) (fixed C z _ _)
  neg h := write (Pure.imageNeg _) (C.neg (imageRead h))
  conj h r := write (Pure.imageJoin _ _) (C.conj (imageRead h) (imageRead r))
  ex h := write (Pure.imageExists _) (C.ex (imageRead h))

def translated (C : Closed P) (z : Term n) (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (holds P z (Pure.image (Expose.body a b))) :=
  imageRead (BodyInduction.body (image C) z h)

end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
