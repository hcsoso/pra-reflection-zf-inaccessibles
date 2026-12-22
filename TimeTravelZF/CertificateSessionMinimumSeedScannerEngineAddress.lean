import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineBook
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace CodeValidity
open Indexed (X W fetch scan)
open SourceProgram (tagged paired literal)
open SourceProgram.Checked (ok tagOk pairOk literalOk)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Scan.MP (lhs)
variable {n : Nat} {Δ : List (Formula n)} {x y a b i d : Term n}
variable {p q s : Program 2}

open AddressCode (app label pair pack packCtx packStep cell unpack nil)
def binary (f : Program 2) (h : Proof Δ (ok x)) (k : Proof Δ (ok y)) :
    Proof Δ (ok (AddressCode.app f x y)) :=
  SeedSymbols.move (SourceProgram.Checked.codeEq (program f) (.equation (.proj 0 (Scan.slots x y)))
    (.equation (.proj 1 (Scan.slots x y)))) (JournalCode.twoOk (fixedSymbol f) h k)

def packBase (d : Term n) : Proof Δ (ok (.binary packCtx .zero d)) :=
  SeedSymbols.move ((foldNil (constNat 1 (program (Source.Quote.lit 0))) packStep d).eqTrans
    (constantAt _ _)) (fixedSymbol (Source.Quote.lit 0))

def packNext (x y d : Term n) (h : Proof Δ (ok (.binary packCtx y d))) :
    Proof Δ (ok (.binary packCtx (cons x y) d)) := by
  let σ := Scan.inputs x (.binary packCtx y d) d
  have e := (foldCons (Δ := Δ) (constNat 1 (program (Source.Quote.lit 0))) packStep x y d).eqTrans
    (binaryComp (AddressCode.combine .nodeCode) _ _ σ
      (unaryComp AddressCode.quote _ σ (.equation (.proj 0 σ))) (.equation (.proj 1 σ)))
  exact SeedSymbols.move e (binary .nodeCode (quote x) h)

def packOk (x : Term n) : Proof Δ (ok (pack x)) := by
  refine decode (p := packCtx) (Prefix.run _ ?_ x .zero)
  intro m Γ i t h
  apply encode
  refine casesOf (zeroCases i) ?_ ?_
  · exact SeedSymbols.move (mapTwo packCtx assumeEq (.refl t)) (packBase t)
  · let H := Formula.eq i (.unary .succ (.unary .pred i))
    have nz : Proof (H :: Γ) (nonzeroTerm i) := liveEq (Proof.symmEq assumeEq) (.succNotZero _)
    have e := (PairRange.nonempty nz).symmEq
    have r := liveEq (mapTwo (Prefix.before (check packCtx)) e (.refl t)) (PRA.under H h)
    exact SeedSymbols.move (mapTwo packCtx e (.refl t))
      (packNext _ _ _ (decode (Prefix.get _ r (rightBound _ _))))

def labelOk (j : Nat) (h : Proof Δ (ok x)) : Proof Δ (ok (label j x)) :=
  binary .nodeCode (fixedSymbol (Source.Quote.lit j)) h

def cellOk (g : Term n) (h : Proof Δ (ok x)) (k : Proof Δ (ok y)) :
    Proof Δ (ok (cell 1 x g y AddressCode.nil)) :=
  binary .nodeCode (binary .pairCode (fixedSymbol (Source.Quote.lit 1))
    (binary .pairCode h (packOk g))) (binary .pairCode k (fixedSymbol (Source.Quote.lit 0)))

def unpackOk (a b g : Term n) (k : Proof Δ (ok x)) : Proof Δ (ok (unpack a b g x)) :=
  cellOk _ (labelOk 3 (binary .pairCode (quote a) (quote b))) k

open OpenCode (Part)
def instruction (p : Part) (i u : Term n) : Proof Δ (ok (p.instruction i u)) := by
  cases p with
  | number => exact labelOk 8 (quote _)
  | object => exact labelOk 6 (quote _)
  | row => exact labelOk 3 (binary .pairCode (quote _) (quote _))

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
