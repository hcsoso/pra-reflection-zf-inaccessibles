import TimeTravelZF.FreshRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Lowering ZF.Bisimulation

def keyTerm (a i : Term n) := Term.binary .pairCode a i
def result (a i : Term n) := Term.binary (Commute.targetRename instantiateIndex) a i
def denied (a : Term n) := tagTerm 8 (tagTerm 10 a)
def principal : Program 2 := fixed 8 (fixed 10 (leftCode.apply₁ (.proj 0)))
def child : Program 2 :=
  let p : Program 2 := .proj 0
  let f := (Commute.targetRename instantiateIndex).apply₂ (leftCode.apply₁ p) (rightCode.apply₁ p)
  nodeCode.apply₂ (fixed 8 f) (.proj 1)
/-- Opcode 7 reads this formula from the parent input list. The
child's proof alone does not guarantee that the lookup succeeds. -/
def supplied (l : Term n) := tl (hd (ctx l))
def supplyP : Program 3 :=
  contextMember.apply₂ contextP (bodyP (tagP (contextOf.apply₁ leftP)))
def rule := gate supplyP (constNat 3 1) (unaryRule 7 principal child)

def supplyEq {x g l y z : Term n} (eg : Proof Δ (.eq (ctx x) g))
    (el : Proof Δ (.eq (lhs x) l)) :
    Proof Δ (.eq (.app supplyP (input x y z)) (.binary .contextMember g (supplied l))) :=
  binaryComp .contextMember _ _ (input x y z) ((readCtx (currentEq _ _ _)).eqTrans eg)
    (moreEq (firstEq (readCtx ((leftEq _ _ _).eqTrans el))))

def suppliedEq {l b g : Term n} (e : Proof Δ (.eq (ctx l) (deniedCtx b g))) :
    Proof Δ (.eq (supplied l) b) :=
  (mapOne .rightCode (mapOne .pred ((mapOne .leftCode (mapOne .pred e)).eqTrans
    (headEq _ _)))).eqTrans (tailEq _ _)

def intro {q : Program 3} (path : Includes rule q) {p g l f b : Term n}
    (ef : Proof Δ (.eq (.binary principal p g) f))
    (ec : Proof Δ (.eq (.binary child p g) (deniedCtx b g)))
    (mem : Proof Δ (present g f)) (pos : Proof Δ (present g b))
    (ok : Proof Δ (provesAt q l (deniedCtx b g))) :
    Proof Δ (provesAt q (unaryCell 7 p g l) g) := by
  let x := unaryCell 7 p g l
  let y := Term.unary (scan q) l
  let z : Term n := .unary (scan q) .zero
  have eg : Proof Δ (.eq (ctx x) g) := cellContext _ _ _ _ _
  have el : Proof Δ (.eq (lhs x) l) := cellLeft _ _ _ _ _
  have hit := memTransport (.refl g) (suppliedEq (Proof.conjLeft (recover ok))) pos
  exact cellIntro path (gateIntro (supplyEq (y := y) (z := z) eg el) (oneEq _) hit
    ((unaryTest 7 principal child x p g l y z f (deniedCtx b g)
      (cellArgument _ _ _ _ _ _) eg el ef ec).intro (.conjIntro (.refl _)
        (.conjIntro mem (recover ok)))))

def openRule {q : Program 3} {x g : Term n} (h : Proof Δ (enabled rule q x g)) :
    Proof Δ (.conj (present g (supplied (lhs x)))
      (enabled (unaryRule 7 principal child) q x g)) := by
  let ys := input x (.unary (scan q) (lhs x)) (.unary (scan q) (rhs x))
  have e := gateElim (c := unaryRule 7 principal child) (xs := ys)
    (supplyEq (x := x) (Proof.conjLeft h) (.refl _)) (oneEq ys) (Proof.conjRight h)
  exact .conjIntro (.conjLeft e) (.conjIntro (.conjLeft h) (.conjRight e))

def principalEq (a i g : Term n) :
    Proof Δ (.eq (.binary principal (keyTerm a i) g) (denied a)) := by
  let xs : Fin 2 → Term n := Fin.cases (keyTerm a i) (Fin.cases g Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (keyTerm a i)) := .equation (.proj 0 xs)
  exact fixedEq 8 (fixedEq 10 ((unaryComp .leftCode _ xs e).eqTrans (pairFields.left a i)))

def childEq (a i g : Term n) :
    Proof Δ (.eq (.binary child (keyTerm a i) g) (deniedCtx (result a i) g)) := by
  let xs : Fin 2 → Term n := Fin.cases (keyTerm a i) (Fin.cases g Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (keyTerm a i)) := .equation (.proj 0 xs)
  have f := binaryComp (Commute.targetRename instantiateIndex) _ _ xs
    ((unaryComp .leftCode _ xs e).eqTrans (pairFields.left a i))
    ((unaryComp .rightCode _ xs e).eqTrans (pairFields.right a i))
  exact binaryComp .nodeCode _ (.proj 1) xs (fixedEq 8 f) (.equation (.proj 1 xs))

def expanded (p g l b : Term n) :=
  let h := push b g
  cutCell b g (unaryCell 7 p h (clashCell b (deniedCtx b h))) l

def derive {q : Program 3} (cuts : Includes cutRule q) (clashes : Includes clashRule q)
    (instances : Includes rule q) {a i g l : Term n}
    (mem : Proof Δ (present g (denied a)))
    (ok : Proof Δ (provesAt q l (deniedCtx (result a i) g))) :
    Proof Δ (provesAt q (expanded (keyTerm a i) g l (result a i)) g) := by
  let b := result a i
  let h := push b g
  have leaf := clash clashes (presentTail (tagTerm 8 b) (presentHead b g (Δ := Δ)))
    (presentHead (tagTerm 8 b) h)
  exact cut cuts (Inst.intro instances (principalEq a i h) (childEq a i h)
    (presentTail b mem) (presentHead b g) leaf) ok

def lowerInstance {p g l b : Term n} (h : Proof Δ (.eq (ctx (lowered l)) (deniedCtx b g))) :
    Proof Δ (.eq (lowered (unaryCell 7 p g l)) (expanded p g (lowered l) b)) := by
  let xs := lowerArgs (unaryCell 7 p g l)
  have f := lowerFields (Δ := Δ) .one (tagTerm 7 p) g l .zero
  have tag := (firstEq f.op).eqTrans (headEq (.numeral 7) p)
  have c := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq f.left))).eqTrans h
  have v := (firstEq c).eqTrans (headEq (tagTerm 8 b) g)
  have a := (moreEq v).eqTrans (tailEq _ _)
  have ga := binaryComp .nodeCode _ _ xs a f.ctx
  have z := numeralEquation (Δ := Δ) xs 0
  have leaf := buildCell 0 (fixedEq 0 a) (binaryComp .nodeCode _ _ xs (fixedEq 8 a) ga) z z
  have u := buildCell 1 f.op ga leaf z
  exact (lowerOne _ _ _).eqTrans (skipLt 5 2 _ tag (skipLt 6 1 _ tag (skipLt 7 0 _ tag
    (takeLt 7 _ tag (buildCell 3 (fixedEq 2 a) f.ctx u f.left)))))

def sourceEq (a i g l : Term n) :
    Proof Δ (.eq (.ternary (Source.instanceP templates) (keyTerm a i) g l)
      (unaryCell 7 (keyTerm (rendered a) i) (translated g) l)) := by
  let xs := input (keyTerm a i) g l
  have p : Proof Δ (.eq (.app (.proj 0) xs) (keyTerm a i)) := .equation (.proj 0 xs)
  have u := unaryComp (Source.render templates) _ xs
    ((unaryComp .leftCode _ xs p).eqTrans (pairFields.left a i))
  have v := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right a i)
  have c := unaryComp (Δ := Δ) (Source.ctx templates) (.proj 1) xs (.equation (.proj 1 xs))
  have left : Proof Δ (.eq (.app (.proj 2) xs) l) := .equation (.proj 2 xs)
  exact buildCell 1 (fixedEq 7 (binaryComp .pairCode _ _ xs u v)) c left (numeralEquation xs 0)

end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
