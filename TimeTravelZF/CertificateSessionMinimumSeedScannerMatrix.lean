import TimeTravelZF.CertificateSessionMinimumSeedScannerReceipt
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

namespace Matrix
open Scan.MP
open SeedDenotation (tagEq pairEq tagOk pairOk)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail lhsLt rhsLt)
open Script.Scan (liveEq nonzeroTerm)
variable {w a b x y i j d : Term n} {f g : Program 2}

def shape (x : Term n) := Term.binary MatrixCode.shape x .zero
def test := Descent.normalize (TreeScan.Travel.Inputs.Test.code (expression (.var (n := 2) 1) (shape (.var 0))))

theorem spec (x w : Term n) :
    (expression (.var 1) (shape (.var 0))).subst (slots x w) = expression w (shape x) := by
  simp only [expression,shape,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def read (h : Proof Δ (Prefix.holds test x w)) : Proof Δ (expression w (shape x)) := by
  rw [← spec]
  exact (TreeScan.Travel.Inputs.Test.correct (slots x w) (.eq _ _)).take (Descent.take h)

def write (h : Proof Δ (expression w (shape x))) : Proof Δ (Prefix.holds test x w) := by
  rw [← spec] at h
  exact Descent.give ((TreeScan.Travel.Inputs.Test.correct (slots x w) (.eq _ _)).give h)

def fields := DenialCode.paired (Target.numerals.apply₁ Target.l) (Target.numerals.apply₁ Target.r)
def stage (x : Term n) := env MatrixCode.step x .zero

def atom (j : Nat) (w x : Term n) :
    Proof Δ (expression w (.app (DenialCode.tagged j fields) (stage x))) :=
  moveExpr (tagEq j (pairEq (unaryComp Target.numerals _ _ (.refl _))
    (unaryComp Target.numerals _ _ (.refl _)))) (tagOk _ (pairOk (numeralOk _ _) (numeralOk _ _)))

def either (j : Nat) (h : Proof Δ (expression w (.app f (stage x))))
    (k : Proof Δ (expression w (.app g (stage x)))) :
    Proof Δ (expression w (.app (Symbol.branch j f g) (stage x))) := by
  let p := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app p (stage x)) .zero) ?_ ?_
  · exact moveExpr (takeZero p g f _ assumeEq (.refl _)) (PRA.under _ k)
  · exact moveExpr (takeSucc p g f _ ((zeroCases _).impElim (.logical (.premise .zero)))
      (.refl _)) (PRA.under _ h)

def zero (w : Term n) : Proof Δ (expression w (shape .zero)) := by
  let σ := stage (.zero (n := n))
  let ρ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have tag := (unaryComp tailP _ σ (sourceAt (Δ := Δ) MatrixCode.step .zero .zero)).eqTrans
    ((unaryComp .leftCode .pred ρ predZero).eqTrans leftZero)
  have h : Proof Δ (.eq (.app (Symbol.flag (lhs X) (constNat 2 0)) σ) .one) :=
    gateIntro tag (constantAt 0 σ) (.refl _) (constantAt 1 σ)
  exact moveExpr ((unfoldAt MatrixCode.step _ _).eqTrans (takeSucc _ _ _ σ h (.refl _))) (atom 0 w .zero)

def node (h : Proof Δ (Prefix.below test (split i x y) w)) :
    Proof Δ (expression w (shape (split i x y))) := by
  have l := read (Prefix.get _ h (lhsLt i x y))
  have r := read (Prefix.get _ h (rhsLt i x y))
  have sub := read (Prefix.get _ h (rightBound i (TreeScan.Travel.pair x y)))
  have raw := fromTail (Δ := Δ) MatrixCode.step i (TreeScan.Travel.pair x y) .zero
  have e := pairEq (fromLeft (Δ := Δ) MatrixCode.step i x y .zero) (fromRight MatrixCode.step i x y .zero)
  exact moveExpr (unfoldAt MatrixCode.step _ _) (either 0 (atom 0 _ _) (either 1 (atom 1 _ _)
    (either 2 (moveExpr (tagEq 2 raw) (tagOk 2 sub)) (either 3
      (moveExpr (tagEq 3 e) (tagOk 3 (pairOk l r))) (moveExpr (tagEq 4 raw) (tagOk 4 sub))))))

def step : Prefix.Step test := by
  intro j Γ x w h
  refine write (TreeScan.Orient.split (.eq x .zero) ?_ ?_)
  · exact moveExpr (mapTwo MatrixCode.shape assumeEq (.refl _)) (zero w)
  · let H := nonzeroTerm x
    have p := PairRange.nonempty (Δ := H :: Γ) (x := x) (.logical (.premise .zero))
    have e := p.symmEq.eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
    exact moveExpr (mapTwo MatrixCode.shape e (.refl _))
      (node (liveEq (mapTwo (Prefix.before test) e (.refl _)) (PRA.under _ h)))

def valid (w x : Term n) : Proof Δ (expression w (shape x)) := read (Prefix.run test step x w)

def bodyOk (w : Term n) (σ : Fin 2 → Term n) :
    Proof Δ (expression w (.app MatrixCode.body σ)) :=
  moveExpr (binaryComp MatrixCode.shape _ _ σ (.refl _) (.equation (.zero σ))) (valid _ _)
end Matrix
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
