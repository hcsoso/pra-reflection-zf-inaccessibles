import TimeTravelZF.CloseBinder

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Close
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (single wrap addBinder universal repeatP)
open Source.Matrix (cons flipP witnessP)
open Source.Clause (renderP)

variable {q : Program 3} {a i k d g l x y : Term n}

def run (i a l : Term n) := Term.binary (repeatP Source.Schema.advance) i (.binary .pairCode a l)
def closed (i a : Term n) := Term.binary closeCode i a
def first (s : Term n) := Term.unary .leftCode s
def proofOf (s : Term n) := Term.unary .rightCode s

def codeZero (a : Term n) : Proof Δ (.eq (closed .zero a) a) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (recBase a (.proj 0) (Program.Schema.allP (.proj 1))).eqTrans
    (.equation (.proj 0 xs))

def codeStep (i a : Term n) :
    Proof Δ (.eq (closed (.unary .succ i) a) (allCode (closed i a))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (closed i a) (Fin.cases a Fin.elim0))
  have h : Proof Δ (.eq (.app (.proj 1) xs) (closed i a)) := .equation (.proj 1 xs)
  exact (recStep i a (.proj 0) (Program.Schema.allP (.proj 1))).eqTrans
    (fixedEq 2 (fixedEq 4 (fixedEq 2 h)))

def runZero (a l : Term n) : Proof Δ (.eq (run .zero a l) (.binary .pairCode a l)) := by
  let x := Term.binary .pairCode a l
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact (recBase x (.proj 0) (Source.Schema.advance.apply₂ (.proj 1) (constNat 3 0))).eqTrans
    (.equation (.proj 0 xs))

def runStep (i a l : Term n) :
    Proof Δ (.eq (run (.unary .succ i) a l) (.binary Source.Schema.advance (run i a l) .zero)) := by
  let x := Term.binary .pairCode a l
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (run i a l) (Fin.cases x Fin.elim0))
  exact (recStep i x (.proj 0) (Source.Schema.advance.apply₂ (.proj 1) (constNat 3 0))).eqTrans
    (binaryComp Source.Schema.advance (.proj 1) _ xs (.equation (.proj 1 xs)) (numeralEquation xs 0))

def valid (q : Program 3) (a l k : Term n) :=
  Formula.conj (fitsAt k a) (rawAt q l (goalCtx a))

def move {b r : Term n} (ea : Proof Δ (.eq a b)) (el : Proof Δ (.eq l r))
    (ek : Proof Δ (.eq k d)) (h : Proof Δ (valid q a l k)) :
    Proof Δ (valid q b r d) :=
  .conjIntro (liveEq (mapTwo scopedZF ek ea) (.conjLeft h))
    (rawMove el.symmEq (mapTwo .nodeCode (mapOne (Source.render templates)
      (mapTwo .nodeCode (.refl _) ea.symmEq)) (.refl _)) (.conjRight h))

def status (q : Program 3) (s a d : Term n) :=
  Formula.conj (.eq (first s) a) (valid q a (proofOf s) d)

def advanceStatus (paths : Paths q) {s : Term n}
    (h : Proof Δ (status q s a (.unary .succ d))) :
    Proof Δ (status q (.binary Source.Schema.advance s .zero) (allCode a) d) := by
  let xs : Fin 2 → Term n := Fin.cases s (Fin.cases .zero Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) s) := .equation (.proj 0 xs)
  have p := (unaryComp .leftCode _ xs x).eqTrans (Proof.conjLeft h)
  have l := unaryComp .rightCode _ xs x
  have old := Proof.conjRight h
  have sc := Proof.conjLeft old
  have next := binder paths p l sc (Proof.conjRight old)
  let f := addBinder (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0))
  have e : Proof Δ (.eq (.binary Source.Schema.advance s .zero) (.binary .pairCode (allCode a) (.app f xs))) :=
    binaryComp .pairCode _ f xs (fixedEq 2 (fixedEq 4 (fixedEq 2 p))) (.refl _)
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .conjIntro ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
    (.conjIntro (allScope sc) (rawMove r (.refl _) next))

def moveStatus {u v b : Term n} (e : Proof Δ (.eq u v)) (f : Proof Δ (.eq a b))
    (h : Proof Δ (status q u a d)) : Proof Δ (status q v b d) :=
  .conjIntro ((mapOne .leftCode e.symmEq).eqTrans ((Proof.conjLeft h).eqTrans f))
    (move f (mapOne .rightCode e) (.refl _) (.conjRight h))

def invariant (q : Program 3) (a l k i : Term n) :=
  Formula.imp (Internal.lower k i) (status q (run i a l) (closed i a) (.binary .sub k i))

def start (ok : Proof Δ (valid q a l k)) : Proof Δ (invariant q a l k .zero) := by
  have e := runZero (Δ := Δ) a l
  have f := codeZero (Δ := Δ) a
  have u := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have v := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .impIntro (PRA.under _ (.conjIntro (u.eqTrans f.symmEq)
    (move f.symmEq v.symmEq (subZero _).symmEq ok)))

def step (paths : Paths q) (ok : Proof Δ (invariant q a l k i)) :
    Proof Δ (invariant q a l k (.unary .succ i)) := by
  refine .impIntro ?_
  have lt : Proof (Internal.lower k (.unary .succ i) :: Δ)
      (Internal.lower k (.unary .succ i)) := assumeEq
  have old := Proof.impElim (PRA.under _ ok) (withinPrev lt)
  have pos := (Proof.impElim (zeroCases _) (diffLive lt)).eqTrans (mapOne .succ (subSucc k i).symmEq)
  have h := advanceStatus paths (s := run i a l) (a := closed i a)
    (.conjIntro (.conjLeft old) (move (.refl _) (.refl _) pos (.conjRight old)))
  exact moveStatus (runStep _ _ _).symmEq (codeStep _ _).symmEq h

end TreeScan.Close
end TimeTravelZF.Aux.Replay.Numeric.Internal
