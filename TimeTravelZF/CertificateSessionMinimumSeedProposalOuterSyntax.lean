import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLiterals
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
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

namespace TreeSyntax
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}
def ok (x : Term n) := Verify.Grammar.valid x

def check (p : Program 2) :=
  Descent.normalize ((Indexed.scan Verify.Grammar.step).apply₂ p (.zero 2))

def encode (h : Proof Δ (ok (.binary p x d))) : Proof Δ (Prefix.holds (check p) x d) :=
  Descent.give ((binaryComp (Indexed.scan Verify.Grammar.step) p (.zero 2) (Scan.slots x d)
    (.refl _) (.equation (.zero _))).eqTrans h)

def decode (h : Proof Δ (Prefix.holds (check p) x d)) : Proof Δ (ok (.binary p x d)) :=
  (binaryComp (Indexed.scan Verify.Grammar.step) p (.zero 2) (Scan.slots x d)
    (Proof.refl _) (.equation (.zero _))).symmEq.eqTrans (Descent.take h)

def liftTag (j : Nat) (h : Proof Δ (ok (.binary p a b))) :
    Proof Δ (ok (.binary (tagged j p) a b)) :=
  Verify.Grammar.move (SourceProgram.Checked.tagEq j (.refl _)) (tagOk j h)

def liftPair (h : Proof Δ (ok (.binary p a b))) (k : Proof Δ (ok (.binary q a b))) :
    Proof Δ (ok (.binary (paired p q) a b)) :=
  Verify.Grammar.move (SourceProgram.Checked.pairEq (.refl _) (.refl _)) (pairOk h k)

def lit (p : Program 2) (a b : Term n) :
    Proof Δ (ok (.binary (literal.apply₁ p) a b)) :=
  Verify.Grammar.move (unaryComp literal p (Scan.slots a b) (.refl _)) (literalOk _)

def choose (j : Nat) (h : Proof Δ (ok (.binary p a b))) (k : Proof Δ (ok (.binary q a b))) :
    Proof Δ (ok (.binary (Target.choose j p q) a b)) := by
  let z := Symbol.flag (MP.lhs Indexed.X) (constNat 2 j)
  let σ := Scan.slots a b
  refine casesOf (zeroCases (.app z σ)) ?_ ?_
  · exact Verify.Grammar.move (takeZero z q p σ assumeEq (.refl _)) (PRA.under _ k)
  · exact Verify.Grammar.move (takeSucc z q p σ assumeEq (.refl _)) (PRA.under _ h)

def null (p q s : Program 2) (d : Term n)
    (h : Proof Δ (ok (.app p (Assembly.env s .zero d)))) :
    Proof Δ (ok (.app (Target.choose 0 p q) (Assembly.env s .zero d))) := by
  let σ := Assembly.env s .zero d
  let z := Symbol.flag (MP.lhs Indexed.X) (constNat 2 0)
  have e : Proof Δ (.eq (.app (MP.lhs Indexed.X) σ) .zero) :=
    (unaryComp tailP Indexed.X σ (sourceAt s .zero d)).eqTrans tailZero
  have r : Proof Δ (.eq (.app z σ) .one) := gateIntro e (constantAt 0 σ) (.refl _) (constantAt 1 σ)
  exact Verify.Grammar.move (takeSucc z q p σ r (.refl _)) h

def At (s p : Program 2) (x d : Term n) := ok (.app p (Assembly.env s x d))

def Node (s : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (i x y d : Term m),
    let z := Translation.split i x y
    Proof Γ (At s (fetch Target.raw W) z d) →
    Proof Γ (At s (fetch Target.l W) z d) →
    Proof Γ (At s (fetch Target.r W) z d) →
    Proof Γ (At s s z d)

def localNode (rule : Node s) (h : Proof Δ (Prefix.below (check (scan s)) (Translation.split i x y) d)) :
    Proof Δ (ok (.binary (scan s) (Translation.split i x y) d)) :=
  Verify.Grammar.move (unfoldAt _ _ _) (rule i x y d
    (Verify.Grammar.move (fromTail _ _ _ _) (decode (Prefix.get _ h (rightBound _ _))))
    (Verify.Grammar.move (fromLeft _ _ _ _ _) (decode (Prefix.get _ h (lhsLt _ _ _))))
    (Verify.Grammar.move (fromRight _ _ _ _ _) (decode (Prefix.get _ h (rhsLt _ _ _)))))

def total (zero : ∀ {m : Nat} {Γ : List (Formula m)} (u : Term m), Proof Γ (At s s .zero u))
    (rule : Node s) (x d : Term n) : Proof Δ (ok (.binary (scan s) x d)) := by
  refine decode (Prefix.run _ ?_ x d)
  intro m Γ i t h
  apply encode
  refine casesOf (zeroCases i) ?_ ?_
  · exact Verify.Grammar.move ((mapTwo (scan s) assumeEq (.refl t)).eqTrans (unfoldAt s .zero t)) (zero t)
  · let H := Formula.eq i (.unary .succ (.unary .pred i))
    have nz : Proof (H :: Γ) (nonzeroTerm i) := liveEq (Proof.symmEq assumeEq) (.succNotZero _)
    have e := (PairRange.nonempty nz).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact Verify.Grammar.move (mapTwo (scan s) e (.refl t)) (localNode rule
      (liveEq (mapTwo (Prefix.before _) e (.refl t)) (PRA.under H h)))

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
  Verify.Grammar.move (binaryComp EmbeddedCode.shape (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (total embedZero embedRule x .zero)

def interpreted (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.interpreted x)) :=
  Verify.Grammar.move (unaryComp EmbeddedCode.symbol _ (Fin.cases x Fin.elim0) (.refl _)) (symbol _)

def least (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.least x)) :=
  Verify.Grammar.move (unaryComp EmbeddedCode.interpreted _ (Fin.cases x Fin.elim0) (.refl _)) (interpreted _)

def matrix (a b : Term n) : Proof Δ (ok (.binary EmbeddedCode.matrix a b)) :=
  Verify.Grammar.move (unaryComp EmbeddedCode.interpreted _ (Scan.slots a b) (.refl _)) (interpreted _)

def same (x : Term n) : Proof Δ (ok (.unary EmbeddedCode.sameP x)) :=
  Verify.Grammar.move (unaryComp EmbeddedCode.symbol _ (Fin.cases x Fin.elim0) (.refl _)) (symbol _)

def termRule : Node SourceProgram.termStep := by
  intro m Γ i x y d z child left right
  have hi : Proof Γ (At SourceProgram.termStep (Target.c (program (Source.Quote.num .zero))) z d) :=
    Verify.Grammar.move (constantAt _ _) fixedNum
  exact choose 0 (liftTag 0 (lit _ _ _))
    (choose 1 hi (choose 2 (liftTag 2 child)
      (choose 3 (liftTag 3 (liftPair left right)) (liftTag 4 (liftPair left right)))))

def termZero (d : Term n) : Proof Δ (At SourceProgram.termStep SourceProgram.termStep .zero d) :=
  null _ _ _ d (liftTag 0 (lit _ _ _))

def numeric (x d : Term n) : Proof Δ (ok (.binary SourceProgram.termP x d)) :=
  total termZero termRule x d

def number (p q : Program 2) (a b : Term n) : Proof Δ (ok (.binary (SourceProgram.termP.apply₂ p q) a b)) :=
  Verify.Grammar.move (binaryComp SourceProgram.termP p q (Scan.slots a b) (.refl _) (.refl _)) (numeric _ _)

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
  Verify.Grammar.move (binaryComp AddressCode.formulaP (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (total quoteZero quoteRule x .zero)

end TreeSyntax
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer