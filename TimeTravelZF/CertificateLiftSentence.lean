import TimeTravelZF.CertificateLiftExpression

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Lifting
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def openForm (x w : Term n) (ok : Proof Δ (well w x)) :
    Proof Δ (gets Sentence.step (Symbol.ensure X Assembly.select) x w .one) :=
  (unfoldAt Sentence.step x w).symmEq.eqTrans ok

def open0 (ok : Proof Δ (well w (cons (.numeral 0) x))) :
    Proof Δ (gets Sentence.step (Symbol.flag Symbol.tail (.zero 2)) (cons (.numeral 0) x) w .one) := by
  let z := cons (.numeral 0) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app (Symbol.flag Symbol.tail (.zero 2)) (env Sentence.step z w))) :=
    branchHit _ 0 (.refl _)
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

def open1 (ok : Proof Δ (well w (cons (.numeral 1) x))) :
    Proof Δ (gets Sentence.step Sentence.equality (cons (.numeral 1) x) w .one) := by
  let z := cons (.numeral 1) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app Sentence.equality (env Sentence.step z w))) :=
    branchSkip (i := 0) (j := 1) (by decide) _
      (branchHit _ 1 (.refl _))
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

def open2 (ok : Proof Δ (well w (cons (.numeral 2) x))) :
    Proof Δ (gets Sentence.step Sentence.connective (cons (.numeral 2) x) w .one) := by
  let z := cons (.numeral 2) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app Sentence.connective (env Sentence.step z w))) :=
    branchSkip (i := 0) (j := 2) (by decide) _
      (branchSkip (i := 1) (j := 2) (by decide) _
        (branchHit _ 2 (.refl _)))
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

def open3 (ok : Proof Δ (well w (cons (.numeral 3) x))) :
    Proof Δ (gets Sentence.step Sentence.connective (cons (.numeral 3) x) w .one) := by
  let z := cons (.numeral 3) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app Sentence.connective (env Sentence.step z w))) :=
    branchSkip (i := 0) (j := 3) (by decide) _
      (branchSkip (i := 1) (j := 3) (by decide) _
        (branchSkip (i := 2) (j := 3) (by decide) _
          (branchHit _ 3 (.refl _))))
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

def open4 (ok : Proof Δ (well w (cons (.numeral 4) x))) :
    Proof Δ (gets Sentence.step Sentence.quantifier (cons (.numeral 4) x) w .one) := by
  let z := cons (.numeral 4) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app Sentence.quantifier (env Sentence.step z w))) :=
    branchSkip (i := 0) (j := 4) (by decide) _
      (branchSkip (i := 1) (j := 4) (by decide) _
        (branchSkip (i := 2) (j := 4) (by decide) _
          (branchSkip (i := 3) (j := 4) (by decide) _
            (branchHit _ 4 (.refl _)))))
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

def open5 (ok : Proof Δ (well w (cons (.numeral 5) x))) :
    Proof Δ (gets Sentence.step Sentence.quantifier (cons (.numeral 5) x) w .one) := by
  let z := cons (.numeral 5) x
  have e : Proof Δ (gets Sentence.step Assembly.select z w
      (.app Sentence.quantifier (env Sentence.step z w))) :=
    branchSkip (i := 0) (j := 5) (by decide) _
      (branchSkip (i := 1) (j := 5) (by decide) _
        (branchSkip (i := 2) (j := 5) (by decide) _
          (branchSkip (i := 3) (j := 5) (by decide) _
            (branchSkip (i := 4) (j := 5) (by decide) _
              (branchHit _ 5 (.refl _))))))
  exact e.symmEq.eqTrans (ensure (sourceAt Sentence.step z w) (openForm z w ok)).conjRight

end TimeTravelZF.Arithmetic.Certificate.Lifting
