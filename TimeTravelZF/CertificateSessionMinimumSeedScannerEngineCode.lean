import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineThrough
import TimeTravelZF.CertificateQuoteTermCheck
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

def check (p : Program 2) :=
  Descent.normalize (Symbol.valid.apply₂ p (constNat 2 2))

def encode (h : Proof Δ (ok (.binary p x d))) : Proof Δ (Prefix.holds (check p) x d) :=
  Descent.give ((binaryComp Symbol.valid p (constNat 2 2) (Scan.slots x d)
    (.refl _) (constantAt 2 _)).eqTrans h)

def decode (h : Proof Δ (Prefix.holds (check p) x d)) : Proof Δ (ok (.binary p x d)) :=
  (binaryComp Symbol.valid p (constNat 2 2) (Scan.slots x d)
    (Proof.refl _) (constantAt 2 _)).symmEq.eqTrans (Descent.take h)

def liftTag (j : Nat) (h : Proof Δ (ok (.binary p a b))) :
    Proof Δ (ok (.binary (tagged j p) a b)) :=
  SeedSymbols.move (SourceProgram.Checked.tagEq j (.refl _)) (tagOk j h)

def liftPair (h : Proof Δ (ok (.binary p a b))) (k : Proof Δ (ok (.binary q a b))) :
    Proof Δ (ok (.binary (paired p q) a b)) :=
  SeedSymbols.move (SourceProgram.Checked.pairEq (.refl _) (.refl _)) (pairOk h k)

def lit (p : Program 2) (a b : Term n) :
    Proof Δ (ok (.binary (literal.apply₁ p) a b)) :=
  SeedSymbols.move (unaryComp literal p (Scan.slots a b) (.refl _)) (literalOk _)

def choose (j : Nat) (h : Proof Δ (ok (.binary p a b))) (k : Proof Δ (ok (.binary q a b))) :
    Proof Δ (ok (.binary (Target.choose j p q) a b)) := by
  let z := Symbol.flag (lhs X) (constNat 2 j)
  let σ := Scan.slots a b
  refine casesOf (zeroCases (.app z σ)) ?_ ?_
  · exact SeedSymbols.move (takeZero z q p σ assumeEq (.refl _)) (PRA.under _ k)
  · exact SeedSymbols.move (takeSucc z q p σ assumeEq (.refl _)) (PRA.under _ h)

def null (p q s : Program 2) (d : Term n)
    (h : Proof Δ (ok (.app p (Assembly.env s .zero d)))) :
    Proof Δ (ok (.app (Target.choose 0 p q) (Assembly.env s .zero d))) := by
  let σ := Assembly.env s .zero d
  let z := Symbol.flag (lhs X) (constNat 2 0)
  have e : Proof Δ (.eq (.app (lhs X) σ) .zero) :=
    (unaryComp tailP X σ (sourceAt s .zero d)).eqTrans tailZero
  have r : Proof Δ (.eq (.app z σ) .one) := gateIntro e (constantAt 0 σ) (.refl _) (constantAt 1 σ)
  exact SeedSymbols.move (takeSucc z q p σ r (.refl _)) h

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
  SeedSymbols.move (unfoldAt _ _ _) (rule i x y d
    (SeedSymbols.move (fromTail _ _ _ _) (decode (Prefix.get _ h (rightBound _ _))))
    (SeedSymbols.move (fromLeft _ _ _ _ _) (decode (Prefix.get _ h (lhsLt _ _ _))))
    (SeedSymbols.move (fromRight _ _ _ _ _) (decode (Prefix.get _ h (rhsLt _ _ _)))))

def total (zero : ∀ {m : Nat} {Γ : List (Formula m)} (u : Term m), Proof Γ (At s s .zero u))
    (rule : Node s) (x d : Term n) : Proof Δ (ok (.binary (scan s) x d)) := by
  refine decode (Prefix.run _ ?_ x d)
  intro m Γ i t h
  apply encode
  refine casesOf (zeroCases i) ?_ ?_
  · exact SeedSymbols.move ((mapTwo (scan s) assumeEq (.refl t)).eqTrans (unfoldAt s .zero t)) (zero t)
  · let H := Formula.eq i (.unary .succ (.unary .pred i))
    have nz : Proof (H :: Γ) (nonzeroTerm i) := liveEq (Proof.symmEq assumeEq) (.succNotZero _)
    have e := (PairRange.nonempty nz).symmEq.eqTrans
      (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact SeedSymbols.move (mapTwo (scan s) e (.refl t)) (localNode rule
      (liveEq (mapTwo (Prefix.before _) e (.refl t)) (PRA.under H h)))

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
