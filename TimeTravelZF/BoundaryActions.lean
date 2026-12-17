import TimeTravelZF.BoundaryTransport
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan Zero.PR

def dispatch (tag draw trip : Term n) :=
  Term.ternary .ifZero tag draw (.ternary .ifZero (.unary .pred tag) trip .zero)

def openAdvance (d t : Program 3) (N x a : Term n) :
    Proof Δ (.eq (.ternary (Program.Replay.advance d t) N x a)
      (.ternary .ifZero x .zero (.ternary .ifZero a .zero
        (dispatch (hd a) (.ternary d N (.unary .pred x) (tl a))
          (.ternary t N (.unary .pred x) (tl a)))))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases x (Fin.cases a Fin.elim0))
  have hn : Proof Δ (.eq (.app (.proj 0) xs) N) := .equation (.proj 0 xs)
  have hx : Proof Δ (.eq (.app (.proj 1) xs) x) := .equation (.proj 1 xs)
  have ha : Proof Δ (.eq (.app (.proj 2) xs) a) := .equation (.proj 2 xs)
  have z := numeralEquation (Δ := Δ) xs 0
  have raw := unaryComp .pred _ xs ha
  have tag := unaryComp .leftCode _ xs raw
  have pay := unaryComp .rightCode _ xs raw
  have val := unaryComp .pred _ xs hx
  have draw := ternaryComp d _ _ _ xs hn val pay
  have trip := ternaryComp t _ _ _ xs hn val pay
  have other := ternaryComp .ifZero _ _ _ xs (unaryComp .pred _ xs tag) trip z
  have act := ternaryComp .ifZero _ _ _ xs tag draw other
  exact ternaryComp .ifZero _ _ _ xs hx z (ternaryComp .ifZero _ _ _ xs ha z act)

def openChunk (x a : Term n) :
    Proof Δ (.eq (.binary chunkCode x a)
      (.ternary .ifZero (hd a) (.binary drawTape x (tl a)) (.unary tripTape (tl a)))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases a Fin.elim0)
  have ha : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  have raw := unaryComp .pred _ xs ha
  have pay := unaryComp .rightCode _ xs raw
  exact ternaryComp .ifZero _ _ _ xs (unaryComp .leftCode _ xs raw)
    (binaryComp drawTape (.proj 0) _ xs (.equation (.proj 0 xs)) pay)
    (unaryComp tripTape _ xs pay)

namespace Pairing
variable (C : Pairing) {x y : Term n}

def use (action : Program 3) (N x a : Term n) :=
  Term.ternary action N (.unary .pred x) a

def dispatchEq (h : Proof Δ (nonzeroTerm (C.next N x a))) :
    Proof Δ (.eq (C.next N x a)
      (dispatch (hd a) (use C.draw N x (tl a)) (use C.trip N x (tl a)))) := by
  have e := openAdvance (Δ := Δ) C.draw C.trip N x a
  have first := e.eqTrans (passLive (C.previousLive h))
  exact first.eqTrans (passLive (needLive (liveEq first h)))

def afterEq {u : Term n} (N x y a : Term n)
    (e : Proof Δ (.eq (.binary chunkCode (.unary .pred x) a) u)) :
    Proof Δ (.eq (C.after N x y a) (block C.move (.unary .succ N) y u)) :=
  mapTwo (Lists.fold rightCode (blockStep C.move)) e (.refl _)

def drawEq (h : Proof Δ (nonzeroTerm (C.next N x a))) (tag : Proof Δ (.eq (hd a) .zero)) :
    Proof Δ (.eq (C.next N x a) (use C.draw N x (tl a))) :=
  (C.dispatchEq h).eqTrans ((mapThree .ifZero tag (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def tripEq (h : Proof Δ (nonzeroTerm (C.next N x a))) (tag : Proof Δ (nonzeroTerm (hd a))) :
    Proof Δ (.eq (C.next N x a) (use C.trip N x (tl a))) := by
  have positive : Proof Δ (.eq (hd a) (.unary .succ (.unary .pred (hd a)))) :=
    .impElim (zeroCases _) tag
  have e := (C.dispatchEq h).eqTrans
    ((mapThree .ifZero positive (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  have z := needZero (liveEq e h)
  exact e.eqTrans ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

structure Rules (rel : Program 3) where
  start : ∀ {n : Nat} {Δ : List (Formula n)} (b p : Term n),
    let N := Term.unary .succ b
    Proof Δ (linked rel N (C.first N) (C.second N p))
  draw : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
    let N := Term.unary .succ b
    Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) →
    Proof Δ (nonzeroTerm (use C.draw N x a)) →
    Proof Δ (linked rel N (use C.draw N x a)
      (block C.move (.unary .succ N) y (.binary drawTape (.unary .pred x) a)))
  trip : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
    let N := Term.unary .succ b
    Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) →
    Proof Δ (nonzeroTerm (use C.trip N x a)) →
    Proof Δ (linked rel N (use C.trip N x a)
      (block C.move (.unary .succ N) y (.unary tripTape a)))

def Rules.localProof {C : Pairing} {rel : Program 3} (R : C.Rules rel) : C.Local rel where
  start := R.start
  maintain := by
    intro n Δ b x y a N old h
    have live := C.previousLive h
    refine TreeScan.Orient.split (.eq (hd a) .zero) ?_ ?_
    · let P := Formula.eq (hd a) .zero
      have tag : Proof (P :: Δ) P := assumeEq
      have e := C.drawEq (PRA.under _ h) tag
      have ch := (openChunk (Δ := P :: Δ) (.unary .pred x) a).eqTrans
        ((mapThree .ifZero tag (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
      exact linkEq e (C.afterEq N x y a ch)
        (R.draw b x y (tl a) (PRA.under _ live) (PRA.under _ old) (liveEq e (PRA.under _ h)))
    · let P := nonzeroTerm (hd a)
      have tag : Proof (P :: Δ) P := .logical (.premise .zero)
      have e := C.tripEq (PRA.under _ h) tag
      have ch := (openChunk (Δ := P :: Δ) (.unary .pred x) a).eqTrans
        ((mapThree .ifZero (.impElim (zeroCases _) tag) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
      exact linkEq e (C.afterEq N x y a ch)
        (R.trip b x y (tl a) (PRA.under _ live) (PRA.under _ old) (liveEq e (PRA.under _ h)))

end Pairing

end TimeTravelZF.Inaccessible.Deduction
