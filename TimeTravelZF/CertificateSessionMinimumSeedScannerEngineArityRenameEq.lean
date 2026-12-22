import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityInstanceEq
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

namespace Rename
open Indexed (X W fetch)
open RenameCode (step rename branch)
variable {k : Term n} {f : Program 3}
def rn (x d k : Term n) := Term.ternary rename x d k
def env (x d k : Term n) := Walk.triple step x d k
def computes (f : Program 3) (x d k a : Term n) := Formula.eq (.app f (env x d k)) a

def hit (g : Program 3) (j : Nat) (h : Proof Δ (computes f (cons (.numeral j) x) d k a)) :
    Proof Δ (computes (branch j f g) (cons (.numeral j) x) d k a) := by
  let r := Walk.Mode.param step k
  let z := cons (.numeral j) x
  let xs := Walk.frame r z d
  have tag := MP.left (Walk.source (Δ := Δ) r z d)
  have u : Proof Δ (Walk.here r z d (Symbol.flag (lhs X) (constNat 2 j)) .one) :=
    gateIntro tag (constantAt j xs) (.refl _) (constantAt 1 xs)
  exact takeSucc _ g f (env z d k) (Walk.lift u) h

def skip {i j : Nat} (lt : i < j) (g : Program 3)
    (h : Proof Δ (computes f (cons (.numeral j) x) d k a)) :
    Proof Δ (computes (branch i g f) (cons (.numeral j) x) d k a) := by
  let r := Walk.Mode.param step k
  let z := cons (.numeral j) x
  let xs := Walk.frame r z d
  have tag := MP.left (Walk.source (Δ := Δ) r z d)
  have v := subtract (Δ := Δ) j i
  have hd : j-i = (j-i-1)+1 := by omega
  rw [hd] at v
  have u : Proof Δ (Walk.here r z d (Symbol.flag (lhs X) (constNat 2 i)) .zero) :=
    (gateEquation _ _ _ xs tag (constantAt i xs)).eqTrans
      ((mapThree .ifZero v (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  exact takeZero _ f g (env z d k) (Walk.lift u) h

def tag (j : Nat) (h : Proof Δ (computes f x d k a)) :
    Proof Δ (computes (RenameCode.wrap j f) x d k (cons (.numeral j) a)) :=
  binaryComp .nodeCode _ _ _ (constantAt j _) h

def raw (i x d k : Term n) :
    Proof Δ (Walk.here (.param step k) (cons i x) d Target.raw x) :=
  MP.right (Walk.source _ _ _)

def fieldL (i x y d k : Term n) :
    Proof Δ (Walk.here (.param step k) (split i x y) d Target.l x) :=
  (unaryComp .leftCode _ _ (raw i _ d k)).eqTrans (pairFields.left x y)

def fieldR (i x y d k : Term n) :
    Proof Δ (Walk.here (.param step k) (split i x y) d Target.r y) :=
  (unaryComp .rightCode _ _ (raw i _ d k)).eqTrans (pairFields.right x y)


def step0 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 0) x) d k) (cons (.numeral 0) (.app (pairCode.apply₂ (RenameCode.shift Target.l) (RenameCode.shift Target.r)) (env (cons (.numeral 0) x) d k)))) := by
  refine (Walk.paramOpen step (cons (.numeral 0) x) d k).eqTrans (hit _ 0 ?_)
  exact tag 0 (.refl _)

def step1 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 1) x) d k) (cons (.numeral 1) (.app (pairCode.apply₂ (RenameCode.shift Target.l) (RenameCode.shift Target.r)) (env (cons (.numeral 1) x) d k)))) := by
  refine (Walk.paramOpen step (cons (.numeral 1) x) d k).eqTrans (skip (i := 0) (j := 1) (by decide) _
    (hit _ 1 ?_))
  exact tag 1 (.refl _)

def step2 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 2) x) d k) (cons (.numeral 2) (.app (pairCode.apply₂ (RenameCode.shift Target.l) (RenameCode.shift Target.r)) (env (cons (.numeral 2) x) d k)))) := by
  refine (Walk.paramOpen step (cons (.numeral 2) x) d k).eqTrans (skip (i := 0) (j := 2) (by decide) _
    (skip (i := 1) (j := 2) (by decide) _
    (hit _ 2 ?_)))
  exact tag 2 (.refl _)

def step3 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 3) x) d k) (cons (.numeral 3) (.app (RenameCode.shift Target.raw) (env (cons (.numeral 3) x) d k)))) := by
  refine (Walk.paramOpen step (cons (.numeral 3) x) d k).eqTrans (skip (i := 0) (j := 3) (by decide) _
    (skip (i := 1) (j := 3) (by decide) _
    (skip (i := 2) (j := 3) (by decide) _
    (hit _ 3 ?_))))
  exact tag 3 (.refl _)

def step4 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 4) x) d k) (cons (.numeral 4) (.app (RenameCode.shift Target.raw) (env (cons (.numeral 4) x) d k)))) := by
  refine (Walk.paramOpen step (cons (.numeral 4) x) d k).eqTrans (skip (i := 0) (j := 4) (by decide) _
    (skip (i := 1) (j := 4) (by decide) _
    (skip (i := 2) (j := 4) (by decide) _
    (skip (i := 3) (j := 4) (by decide) _
    (hit _ 4 ?_)))))
  exact tag 4 (.refl _)

def step5 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 5) x y) d k) (split (.numeral 5) x (.app (RenameCode.shift Target.r) (env (split (.numeral 5) x y) d k)))) := by
  refine (Walk.paramOpen step (split (.numeral 5) x y) d k).eqTrans (skip (i := 0) (j := 5) (by decide) _
    (skip (i := 1) (j := 5) (by decide) _
    (skip (i := 2) (j := 5) (by decide) _
    (skip (i := 3) (j := 5) (by decide) _
    (skip (i := 4) (j := 5) (by decide) _
    (hit _ 5 ?_))))))
  exact tag 5 (binaryComp .pairCode _ _ _ (Walk.lift (fieldL (.numeral 5) x y d k)) (.refl _))

def step6 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 6) x) d k) (cons (.numeral 6) x)) := by
  refine (Walk.paramOpen step (cons (.numeral 6) x) d k).eqTrans (skip (i := 0) (j := 6) (by decide) _
    (skip (i := 1) (j := 6) (by decide) _
    (skip (i := 2) (j := 6) (by decide) _
    (skip (i := 3) (j := 6) (by decide) _
    (skip (i := 4) (j := 6) (by decide) _
    (skip (i := 5) (j := 6) (by decide) _
    (hit _ 6 ?_)))))))
  exact tag 6 (Walk.lift (raw (.numeral 6) x d k))

def step7 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 7) x) d k) (cons (.numeral 7) x)) := by
  refine (Walk.paramOpen step (cons (.numeral 7) x) d k).eqTrans (skip (i := 0) (j := 7) (by decide) _
    (skip (i := 1) (j := 7) (by decide) _
    (skip (i := 2) (j := 7) (by decide) _
    (skip (i := 3) (j := 7) (by decide) _
    (skip (i := 4) (j := 7) (by decide) _
    (skip (i := 5) (j := 7) (by decide) _
    (skip (i := 6) (j := 7) (by decide) _
    (hit _ 7 ?_))))))))
  exact tag 7 (Walk.lift (raw (.numeral 7) x d k))

def step8 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 8) x) d k) (cons (.numeral 8) (rn x d k))) := by
  refine (Walk.paramOpen step (cons (.numeral 8) x) d k).eqTrans (skip (i := 0) (j := 8) (by decide) _
    (skip (i := 1) (j := 8) (by decide) _
    (skip (i := 2) (j := 8) (by decide) _
    (skip (i := 3) (j := 8) (by decide) _
    (skip (i := 4) (j := 8) (by decide) _
    (skip (i := 5) (j := 8) (by decide) _
    (skip (i := 6) (j := 8) (by decide) _
    (skip (i := 7) (j := 8) (by decide) _
    (hit _ 8 ?_)))))))))
  exact tag 8 (Walk.lift (Walk.same (raw (.numeral 8) x d k) (rightBound _ _)))

def step9 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 9) x y) d k) (split (.numeral 9) (rn x d k) (rn y d k))) := by
  refine (Walk.paramOpen step (split (.numeral 9) x y) d k).eqTrans (skip (i := 0) (j := 9) (by decide) _
    (skip (i := 1) (j := 9) (by decide) _
    (skip (i := 2) (j := 9) (by decide) _
    (skip (i := 3) (j := 9) (by decide) _
    (skip (i := 4) (j := 9) (by decide) _
    (skip (i := 5) (j := 9) (by decide) _
    (skip (i := 6) (j := 9) (by decide) _
    (skip (i := 7) (j := 9) (by decide) _
    (skip (i := 8) (j := 9) (by decide) _
    (hit _ 9 ?_))))))))))
  exact tag 9 (binaryComp .pairCode _ _ _
    (Walk.lift (Walk.same (fieldL (.numeral 9) x y d k) (Translation.lhsLt _ _ _)))
    (Walk.lift (Walk.same (fieldR (.numeral 9) x y d k) (Translation.rhsLt _ _ _))))

def step10 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 10) x) d k) (cons (.numeral 10) (rn x (.unary .succ d) k))) := by
  refine (Walk.paramOpen step (cons (.numeral 10) x) d k).eqTrans (skip (i := 0) (j := 10) (by decide) _
    (skip (i := 1) (j := 10) (by decide) _
    (skip (i := 2) (j := 10) (by decide) _
    (skip (i := 3) (j := 10) (by decide) _
    (skip (i := 4) (j := 10) (by decide) _
    (skip (i := 5) (j := 10) (by decide) _
    (skip (i := 6) (j := 10) (by decide) _
    (skip (i := 7) (j := 10) (by decide) _
    (skip (i := 8) (j := 10) (by decide) _
    (skip (i := 9) (j := 10) (by decide) _
    (hit _ 10 ?_)))))))))))
  exact tag 10 (Walk.lift (Walk.deeper (raw (.numeral 10) x d k) (rightBound _ _)))

def step11 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 11) x) d k) (cons (.numeral 11) (rn x d k))) := by
  refine (Walk.paramOpen step (cons (.numeral 11) x) d k).eqTrans (skip (i := 0) (j := 11) (by decide) _
    (skip (i := 1) (j := 11) (by decide) _
    (skip (i := 2) (j := 11) (by decide) _
    (skip (i := 3) (j := 11) (by decide) _
    (skip (i := 4) (j := 11) (by decide) _
    (skip (i := 5) (j := 11) (by decide) _
    (skip (i := 6) (j := 11) (by decide) _
    (skip (i := 7) (j := 11) (by decide) _
    (skip (i := 8) (j := 11) (by decide) _
    (skip (i := 9) (j := 11) (by decide) _
    (skip (i := 10) (j := 11) (by decide) _
    ?_)))))))))))
  exact tag 11 (Walk.lift (Walk.same (raw (.numeral 11) x d k) (rightBound _ _)))

end Rename

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
