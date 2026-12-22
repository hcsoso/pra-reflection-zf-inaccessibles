import TimeTravelZF.CertificateSessionMinimumBodyCourse
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BodyInduction
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b i r m : Term n}
set_option maxHeartbeats 260000
set_option maxRecDepth 6000

variable {P : Program 2}

open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Script.Scan (needLive)

namespace Read
open Script.Scan
open Rename (key index remaining original tag body readAt)
def args (s : Program 3) (a r k : Term n) := input (key a r)
  (.binary (paramTable s) (key a r) k) k

def root (s : Program 3) (a r k : Term n) :
    Proof Δ (.eq (.app index (args s a r k)) (key a r)) :=
  .equation (.proj 0 (args s a r k))

def allowance (s : Program 3) (a r k : Term n) :
    Proof Δ (.eq (.app remaining (args s a r k)) r) :=
  (unaryComp .rightCode _ _ (root s a r k)).eqTrans (pairFields.right _ _)

def code (s : Program 3) (a r k : Term n) :
    Proof Δ (.eq (.app original (args s a r k)) a) :=
  (unaryComp .leftCode _ _ (root s a r k)).eqTrans (pairFields.left _ _)

def top (s : Program 3) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app Rename.tag (args s (tagTerm i a) r k)) (.numeral i)) :=
  (firstEq (code s _ r k)).eqTrans (headEq _ _)

def payload (s : Program 3) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app body (args s (tagTerm i a) r k)) a) :=
  (moreEq (code s _ r k)).eqTrans (tailEq _ _)

def read {s : Program 3} {a r k b t : Term n} {p q : Program 3}
    (hp : Proof Δ (.eq (.app p (args s a r k)) b))
    (hq : Proof Δ (.eq (.app q (args s a r k)) t))
    (lt : Proof Δ (Internal.lower (key a r) (.unary .succ (key b t)))) :
    Proof Δ (.eq (.app (readAt p q) (args s a r k)) (entry s b t k)) := by
  let xs := args s a r k
  exact (ternaryComp .readTable _ (.proj 1) _ xs (root s a r k) (.equation (.proj 1 xs))
    (binaryComp .pairCode _ _ xs hp hq)).eqTrans (paramRead s k lt)


end Read

def predNum (i : Nat) : Proof Δ (.eq (.unary .pred (.numeral i)) (.numeral (i-1))) := by
  cases i with
  | zero => exact predZero
  | succ i => exact predSucc _

def difference (i j : Nat) :
    Proof Δ (.eq (.binary .sub (.numeral i) (.numeral j)) (.numeral (i-j))) := by
  induction j with
  | zero => exact subZero _
  | succ j ih =>
    exact (subSucc _ _).eqTrans ((mapOne .pred ih).eqTrans (predNum (i-j)))

variable {ρ : Fin 3 → Term n} {p q u : Program 3} {j : Nat}
def skip (k : Nat) (e : Proof Δ (.eq (.app p ρ) (.numeral j))) (hk : k-j = 0)
    (h : Proof Δ (holds P z (.app u ρ))) :
    Proof Δ (holds P z (.app (ifLt p (constNat 3 k) q u) ρ)) := by
  have eq := (binaryComp .sub _ _ ρ (constantAt k _) e).eqTrans (difference k j)
  rw [hk] at eq
  exact move (takeZero _ _ _ ρ eq (.refl _)) h

def hit (e : Proof Δ (.eq (.app p ρ) (.numeral j)))
    (h : Proof Δ (holds P z (.app q ρ))) :
    Proof Δ (holds P z (.app (ifLt p (constNat 3 (j+1)) q u) ρ)) := by
  have eq := (binaryComp .sub _ _ ρ (constantAt (j+1) _) e).eqTrans (difference (j+1) j)
  rw [Nat.add_sub_cancel_left] at eq
  exact move (takeSucc _ _ _ ρ (i := .zero) eq (.refl _)) h

def bothLive {p q : Program 1}
    (e : Proof Δ (.eq (.unary p a) (joinValue (.unary q x) (.unary q y))))
    (ok : Proof Δ (nonzeroTerm (.unary p a))) :
    Proof Δ (.conj (nonzeroTerm (.unary q x)) (nonzeroTerm (.unary q y))) := by
  have h := liveEq e ok
  have l := needLive h
  exact .conjIntro l (needLive (liveEq (Script.Scan.passLive
    (y := .ternary .ifZero (.unary q y) .zero (TreeScan.larger (.unary q x) (.unary q y))) l) h))

end TimeTravelZF.Arithmetic.Certificate.BodyInduction
