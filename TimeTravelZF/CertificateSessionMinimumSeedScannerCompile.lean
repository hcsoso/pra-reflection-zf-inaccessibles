import TimeTravelZF.CertificateSessionMinimumSeedScannerRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

def arg (x : Term n) := counted CompileTerm.step x .zero
def out (x : Term n) := Term.unary compiler x

def run (x : Term n) : Proof Δ (.eq (out x) (.binary expr x .zero)) :=
  binaryComp expr _ _ (Fin.cases x Fin.elim0) (.equation (.proj 0 _)) (.equation (.zero _))

def literal (x : Term n) :
    Proof Δ (.eq (out (cons .zero x)) (cons (.numeral 2) x)) := by
  have h := sourceAt (Δ := Δ) CompileTerm.step (cons .zero x) .zero
  refine (run _).eqTrans (firstAt (f := termPart) vectorP ?_)
  exact takeZero _ _ _ _ (MP.left h) (pairAt (constantAt 2 _) (MP.right h))

def application (a b x : Term n) :
    Proof Δ (.eq (out (appCode a b x)) (Fuel.compose a b (arg x))) := by
  let t := appCode a b x
  let σ := env CompileTerm.step t .zero
  have h := sourceAt (Δ := Δ) CompileTerm.step t .zero
  have v := MP.right h
  have c := MP.right v
  have r := prior (MP.right c) (depthAt _ _ _) (WidthScan.less .zero (appBound _ _ _))
  refine (run _).eqTrans (firstAt (f := termPart) vectorP ?_)
  exact takeSucc _ _ _ σ (MP.left h) (pairAt (constantAt 3 σ) (pairAt (MP.left v)
    (pairAt (MP.left c) (unaryComp .rightCode _ σ r))))

def empty : Proof Δ (.eq (arg .zero) .zero) :=
  lastAt termPart (k := vectorP) (takeZero X _ _ _ (sourceAt _ _ _) (.equation (.zero _)))

def child (x y : Term n) :
    Proof Δ (.eq (arg (cons x y)) (cons (out x) (arg y))) := by
  let z := cons x y
  let σ := env CompileTerm.step z .zero
  have h := sourceAt (Δ := Δ) CompileTerm.step z .zero
  have d := depthAt (Δ := Δ) CompileTerm.step z .zero
  have l := prior (MP.left h) d (WidthScan.less .zero (leftBound _ _))
  have r := prior (MP.right h) d (WidthScan.less .zero (rightBound _ _))
  have u := (unaryComp .leftCode _ σ l).eqTrans
    ((unaryComp .leftCode _ (slots x .zero) (.refl (.binary (scan CompileTerm.step) x .zero))).symmEq.eqTrans
      (run x).symmEq)
  exact lastAt termPart (k := vectorP) (takeSucc X _ _ _ (h.eqTrans (nodeEq _ _))
    (pairAt u (unaryComp .rightCode _ σ r)))

def projection (h : Proof Δ (lower w (.unary .succ x))) :
    Proof Δ (symbolOk w (cons (.numeral 2) x)) := by
  have a := sourceAt (Δ := Δ) Symbol.step (cons (.numeral 2) x) w
  refine firstAt (f := Symbol.classify) Symbol.listCheck ?_
  exact takeSucc X _ _ _ (a.eqTrans (nodeEq _ _)) (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 (smallerAt (MP.right a) (depthAt _ _ _) h))))

end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
