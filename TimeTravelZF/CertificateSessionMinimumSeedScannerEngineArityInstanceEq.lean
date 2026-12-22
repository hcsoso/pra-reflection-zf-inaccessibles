import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityRows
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

namespace Instance
open SeedDenotation (tag arithmetic tagEq pairEq tagOk pairOk termProof)
open InstanceCode (formulaP)
open DenialCode (termP)
open SeedDescent (room)
open SourceProgram.Checked.AllowanceRead (target)
def tr (x d : Term n) := Term.binary formulaP x d


def step0 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 0) x y) d) (tag 0 (SeedDenotation.pair (target x) (target y)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 0) x y
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact tagEq 0 (pairEq (unaryComp Target.numerals _ _ (leftAt s (.numeral 0) x y d))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 0) x y d)))

def step1 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 1) x y) d) (tag 1 (SeedDenotation.pair (target x) (target y)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 1) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _
    (branchHit _ 1 ?_))
  exact tagEq 1 (pairEq (unaryComp Target.numerals _ _ (leftAt s (.numeral 1) x y d))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 1) x y d)))

def step2 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 2) x y) d) (tag 2 (SeedDenotation.pair (target x) (target y)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 2) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchHit _ 2 ?_)))
  exact tagEq 2 (pairEq (unaryComp Target.numerals _ _ (leftAt s (.numeral 2) x y d))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 2) x y d)))

def step3 (x d : Term n) :
    Proof Δ (.eq (tr (cons (.numeral 3) x) d) (tag 3 (target x))) := by
  let s := InstanceCode.step
  let z := cons (.numeral 3) x
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchHit _ 3 ?_))))
  exact tagEq 3 (unaryComp Target.numerals _ _ (MP.right (sourceAt s z d)))

def step4 (x d : Term n) :
    Proof Δ (.eq (tr (cons (.numeral 4) x) d) (tag 4 (target x))) := by
  let s := InstanceCode.step
  let z := cons (.numeral 4) x
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchHit _ 4 ?_)))))
  exact tagEq 4 (unaryComp Target.numerals _ _ (MP.right (sourceAt s z d)))

def step5 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 5) x y) d) (tag 5 (SeedDenotation.pair (SeedDenotation.arithmetic x d) (target y)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 5) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 5) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchHit _ 5 ?_))))))
  exact tagEq 5 (pairEq (binaryComp termP _ _ _ (leftAt s (.numeral 5) x y d) (depthAt s z d))
    (unaryComp Target.numerals _ _ (rightAt s (.numeral 5) x y d)))

def step6 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 6) x y) d) (tag 6 (SeedDenotation.pair (SeedDenotation.arithmetic x d) (SeedDenotation.arithmetic y d)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 6) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 6) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchHit _ 6 ?_)))))))
  exact tagEq 6 (pairEq (binaryComp termP _ _ _ (leftAt s (.numeral 6) x y d) (depthAt s z d))
    (binaryComp termP _ _ _ (rightAt s (.numeral 6) x y d) (depthAt s z d)))

def step7 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 7) x y) d) (tag 7 (SeedDenotation.pair (SeedDenotation.arithmetic x d) (SeedDenotation.arithmetic y d)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 7) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 7) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchSkip (i := 6) (by decide) _
    (branchHit _ 7 ?_))))))))
  exact tagEq 7 (pairEq (binaryComp termP _ _ _ (leftAt s (.numeral 7) x y d) (depthAt s z d))
    (binaryComp termP _ _ _ (rightAt s (.numeral 7) x y d) (depthAt s z d)))

def step8 (x d : Term n) :
    Proof Δ (.eq (tr (cons (.numeral 8) x) d) (tag 8 (tr x d))) := by
  let s := InstanceCode.step
  let z := cons (.numeral 8) x
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 8) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchSkip (i := 6) (by decide) _
    (branchSkip (i := 7) (by decide) _
    (branchHit _ 8 ?_)))))))))
  exact tagEq 8 (fromTail s (.numeral 8) x d)

def step9 (x y d : Term n) :
    Proof Δ (.eq (tr (split (.numeral 9) x y) d) (tag 9 (SeedDenotation.pair (tr x d) (tr y d)))) := by
  let s := InstanceCode.step
  let z := split (.numeral 9) x y
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 9) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchSkip (i := 6) (by decide) _
    (branchSkip (i := 7) (by decide) _
    (branchSkip (i := 8) (by decide) _
    (branchHit _ 9 ?_))))))))))
  exact tagEq 9 (pairEq (fromLeft s (.numeral 9) x y d)
    (fromRight s (.numeral 9) x y d))

def step10 (x d : Term n) :
    Proof Δ (.eq (tr (cons (.numeral 10) x) d) (tag 10 (tr x d))) := by
  let s := InstanceCode.step
  let z := cons (.numeral 10) x
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 10) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchSkip (i := 6) (by decide) _
    (branchSkip (i := 7) (by decide) _
    (branchSkip (i := 8) (by decide) _
    (branchSkip (i := 9) (by decide) _
    (branchHit _ 10 ?_)))))))))))
  exact tagEq 10 (fromTail s (.numeral 10) x d)

def step11 (x d : Term n) :
    Proof Δ (.eq (tr (cons (.numeral 11) x) d) (tag 11 (tr x (.unary .succ d)))) := by
  let s := InstanceCode.step
  let z := cons (.numeral 11) x
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 11) (by decide) _
    (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _
    (branchSkip (i := 3) (by decide) _
    (branchSkip (i := 4) (by decide) _
    (branchSkip (i := 5) (by decide) _
    (branchSkip (i := 6) (by decide) _
    (branchSkip (i := 7) (by decide) _
    (branchSkip (i := 8) (by decide) _
    (branchSkip (i := 9) (by decide) _
    (branchSkip (i := 10) (by decide) _
    ?_)))))))))))
  exact tagEq 11 (fromDeeper s (.numeral 11) x d)

def spec : SeedDescent.Spec := ⟨code, SeedDenotation.check formulaP⟩

def nodes (m d t x : Term n) : spec.Case m d (cons t x) := by
  refine spec.dispatch 0 t x (spec.unpack 0 x ?_) ?_
  · intro a b Γ _ _
    exact SeedDenotation.give (p := formulaP) (moveExpr (step0 a b d)
      (tagOk 0 (pairOk (numeralOk _ _) (numeralOk _ _))))
  refine spec.dispatch 1 _ x (spec.unpack 1 x ?_) ?_
  · intro a b Γ _ _
    exact SeedDenotation.give (p := formulaP) (moveExpr (step1 a b d)
      (tagOk 1 (pairOk (numeralOk _ _) (numeralOk _ _))))
  refine spec.dispatch 2 _ x (spec.unpack 2 x ?_) ?_
  · intro a b Γ _ _
    exact SeedDenotation.give (p := formulaP) (moveExpr (step2 a b d)
      (tagOk 2 (pairOk (numeralOk _ _) (numeralOk _ _))))
  refine spec.dispatch 3 _ x ?_ ?_
  · intro Γ _ _
    exact SeedDenotation.give (p := formulaP) (moveExpr (step3 x d)
      (tagOk 3 (numeralOk _ _)))
  refine spec.dispatch 4 _ x ?_ ?_
  · intro Γ _ _
    exact SeedDenotation.give (p := formulaP) (moveExpr (step4 x d)
      (tagOk 4 (numeralOk _ _)))
  refine spec.dispatch 5 _ x (spec.unpack 5 x ?_) ?_
  · intro a b Γ _ ok
    exact SeedDenotation.give (p := formulaP) (moveExpr (step5 a b d)
      (tagOk 5 (pairOk (termProof (fst m) d (Bounds.transport (row a b) ok)) (numeralOk _ _))))
  refine spec.dispatch 6 _ x (spec.unpack 6 x ?_) ?_
  · intro a b Γ _ ok
    have l := Bounds.splitAt (pair6 a b) ok
    exact SeedDenotation.give (p := formulaP) (moveExpr (step6 a b d)
      (tagOk 6 (pairOk (termProof (fst m) d l.conjLeft) (termProof (fst m) d l.conjRight))))
  refine spec.dispatch 7 _ x (spec.unpack 7 x ?_) ?_
  · intro a b Γ _ ok
    have l := Bounds.splitAt (pair7 a b) ok
    exact SeedDenotation.give (p := formulaP) (moveExpr (step7 a b d)
      (tagOk 7 (pairOk (termProof (fst m) d l.conjLeft) (termProof (fst m) d l.conjRight))))
  refine spec.dispatch 8 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.less d (rightBound _ _))
    have inner := Bounds.transport (neg x) ok
    exact SeedDenotation.give (p := formulaP) (moveExpr (step8 x d)
      (tagOk 8 (SeedDenotation.take (p := formulaP) (ih.impElim inner))))
  refine spec.dispatch 9 _ x (spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    have l := Bounds.splitAt (join a b) ok
    have p₁ := spec.usePrior h (WidthScan.less d (Translation.lhsLt _ _ _))
    have p₂ := spec.usePrior h (WidthScan.less d (Translation.rhsLt _ _ _))
    exact SeedDenotation.give (p := formulaP) (moveExpr (step9 a b d)
      (tagOk 9 (pairOk (SeedDenotation.take (p := formulaP) (p₁.impElim l.conjLeft))
      (SeedDenotation.take (p := formulaP) (p₂.impElim l.conjRight)))))
  refine spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.less d (rightBound _ _))
    have inner := Bounds.transport (obj x) ok
    exact SeedDenotation.give (p := formulaP) (moveExpr (step10 x d)
      (tagOk 10 (SeedDenotation.take (p := formulaP) (ih.impElim inner))))
  refine spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.deeper d (rightBound _ _))
    have inner := widen (addSucc (fst m) d).symmEq (child ok)
    exact SeedDenotation.give (p := formulaP) (moveExpr (step11 x d)
      (tagOk 11 (SeedDenotation.take (p := formulaP) (ih.impElim inner))))
  exact spec.impossible (Bounds.overflow rows _ x)

def validAt (m d : Term n) (ok : Proof Δ (valid (Descent.room m d) x)) :
    Proof Δ (expression (.unary .succ m) (tr x d)) := by
  let l : spec.Local := spec.assemble (Bounds.nullEq rows) nodes
  let p := (spec.prove l (pair m .zero) d x).impElim
    (widen (mapTwo .add (pairFields.left m .zero).symmEq (.refl d)) ok)
  exact SeedDenotation.read (p := formulaP) p

def validZero (ok : Proof Δ (valid m x)) :
    Proof Δ (expression (.unary .succ m) (tr x .zero)) :=
  validAt m .zero (widen (addZero m).symmEq ok)

def raised (m d w : Term n) (ok : Proof Δ (valid (Descent.room w d) x)) :
    Proof Δ (expression (Descent.room (.unary .succ w) m) (ChainCode.translate m x d)) :=
  Instancing.raiseOk (tr x d) m (validAt w d ok)

def zero (ok : Proof Δ (valid m x)) :
    Proof Δ (expression (.unary .succ m) (ChainCode.translate .zero x .zero)) :=
  moveExpr (Walk.raisedZero _) (validZero ok)

def atRemaining {i : Term n} (lt : Proof Δ (Internal.lower m i)) (ok : Proof Δ (valid m x)) :
    Proof Δ (expression (.unary .succ m) (ChainCode.translate i (wrap 11 i x) .zero)) := by
  let w := Term.binary .sub m i
  let v := ((closeAll m i x).impElim ok).impElim lt
  let h := raised i .zero w (widen (addZero _).symmEq v)
  have e := (succAdd (Δ := Δ) w i).eqTrans (mapOne .succ ((addComm _ _).eqTrans lt))
  exact (mapTwo Expression.valid (.refl _) e.symmEq).eqTrans h

def underRemaining {i : Term n} (lt : Proof Δ (Internal.lower m (.unary .succ i))) (ok : Proof Δ (valid m x)) :
    Proof Δ (expression (.unary .succ m) (ChainCode.translate (.unary .succ i) (wrap 11 i x) .one)) := by
  let w := Term.binary .sub m (.unary .succ i)
  let v := ((closeAll m i x).impElim ok).impElim (withinPrev lt)
  have q : Proof Δ (.eq (Descent.room w .one) (.binary .sub m i)) :=
    (addSucc w .zero).eqTrans ((mapOne .succ (addZero w)).eqTrans (posDiff lt).symmEq)
  let h := raised (.unary .succ i) .one w (widen q.symmEq v)
  have e := (succAdd (Δ := Δ) w (.unary .succ i)).eqTrans (mapOne .succ ((addComm _ _).eqTrans lt))
  exact (mapTwo Expression.valid (.refl _) e.symmEq).eqTrans h

end Instance
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
