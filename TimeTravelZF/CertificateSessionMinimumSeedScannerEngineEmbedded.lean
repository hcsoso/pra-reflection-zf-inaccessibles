import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineCode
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

def fields (a b : Term n) : Proof Δ (ok (.binary
    (paired (literal.apply₁ Target.l) (literal.apply₁ Target.r)) a b)) :=
  liftPair (lit _ _ _) (lit _ _ _)

def embedRule : Node EmbeddedCode.step := by
  intro m Γ i x y d z child left right
  exact choose 0 (liftTag 0 (fields _ _))
    (choose 1 (liftTag 1 (fields _ _))
      (choose 2 (liftTag 8 child)
        (choose 3 (liftTag 9 (liftPair left right)) (liftTag 10 child))))

def embedZero (d : Term n) : Proof Δ (At EmbeddedCode.step EmbeddedCode.step .zero d) :=
  null _ _ _ d (liftTag 0 (fields _ _))

def symbol (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.symbol x)) :=
  SeedSymbols.move (binaryComp EmbeddedCode.shape (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (total embedZero embedRule x .zero)

def interpreted (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.interpreted x)) :=
  SeedSymbols.move (unaryComp EmbeddedCode.symbol _ (Fin.cases x Fin.elim0) (.refl _)) (symbol _)

def least (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.least x)) :=
  SeedSymbols.move (unaryComp EmbeddedCode.interpreted _ (Fin.cases x Fin.elim0) (.refl _)) (interpreted _)

def matrix (a b : Term n) : Proof Δ (ok (.binary EmbeddedCode.matrix a b)) :=
  SeedSymbols.move (unaryComp EmbeddedCode.interpreted _ (Scan.slots a b) (.refl _)) (interpreted _)

def same (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.sameP x)) :=
  SeedSymbols.move (unaryComp EmbeddedCode.symbol _ (Fin.cases x Fin.elim0) (.refl _)) (symbol _)

def termRule : Node SourceProgram.termStep := by
  intro m Γ i x y d z child left right
  have hi : Proof Γ (At SourceProgram.termStep (Target.c (program (Source.Quote.num .zero))) z d) :=
    SeedSymbols.move (constantAt _ _) (fixedSymbol (Source.Quote.num .zero))
  exact choose 0 (liftTag 0 (lit _ _ _))
    (choose 1 hi (choose 2 (liftTag 2 child)
      (choose 3 (liftTag 3 (liftPair left right)) (liftTag 4 (liftPair left right)))))

def termZero (d : Term n) : Proof Δ (At SourceProgram.termStep SourceProgram.termStep .zero d) :=
  null _ _ _ d (liftTag 0 (lit _ _ _))

def numeric (x d : Term n) : Proof Δ (ok (.binary SourceProgram.termP x d)) :=
  total termZero termRule x d

def number (p q : Program 2) (a b : Term n) : Proof Δ (ok (.binary (SourceProgram.termP.apply₂ p q) a b)) :=
  SeedSymbols.move (binaryComp SourceProgram.termP p q (Scan.slots a b) (.refl _) (.refl _)) (numeric _ _)

def quoteRule : Node AddressCode.step := by
  intro m Γ i x y d z child left right
  let a := WidthScan.key z d
  let b := Term.unary (table AddressCode.step) a
  have l := number (Δ := Γ) Target.l W a b
  have r := number (Δ := Γ) Target.r W a b
  have index := lit (Δ := Γ) Target.raw a b
  have f := fields (Δ := Γ) a b
  exact choose 0 (liftTag 0 f) (choose 1 (liftTag 1 f) (choose 2 (liftTag 2 f)
    (choose 3 (liftTag 3 index) (choose 4 (liftTag 4 index)
      (choose 5 (liftTag 5 (liftPair l (lit Target.r a b)))
        (choose 6 (liftTag 6 (liftPair l r)) (choose 7 (liftTag 7 (liftPair l r))
          (choose 8 (liftTag 8 child) (choose 9 (liftTag 9 (liftPair left right))
            (choose 10 (liftTag 10 child) (liftTag 11 child)))))))))))

def quoteZero (d : Term n) : Proof Δ (At AddressCode.step AddressCode.step .zero d) :=
  null _ _ _ d (liftTag 0 (fields _ _))

def quote (x : Term n) : Proof Δ (ok (AddressCode.quoted x)) :=
  SeedSymbols.move (binaryComp AddressCode.formulaP (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (total quoteZero quoteRule x .zero)

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
