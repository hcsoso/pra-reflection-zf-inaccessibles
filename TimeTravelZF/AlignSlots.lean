import TimeTravelZF.AlignCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Align
open Script.Scan ZF.Bisimulation
open TreeScan.Compare (aligned)

variable {s t : Program 2} {x y a b u v i j d k r w : Term n}

def Tail (s t : Program 2) := ∀ {m : Nat} {Γ : List (Formula m)} (i a b : Term m),
  Proof Γ (.eq (.binary s (.unary .succ i) a) (.binary t (.unary .succ i) b))

def head (s t : Program 2) (x y u v : Term n) :=
  aligned x y (.binary s .zero u) (.binary t .zero v)

def atIndex (tail : Tail s t) (h : Proof Δ (head s t x y u v)) (i : Term n) :
    Proof Δ (aligned x y (.binary s i u) (.binary t i v)) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    exact move (.refl _) (.refl _) (mapTwo s e.symmEq (.refl _)) (mapTwo t e.symmEq (.refl _))
      (PRA.under _ h)
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    exact equal ((mapTwo s e (.refl u)).eqTrans
      ((tail _ _ _).eqTrans (mapTwo t e.symmEq (.refl v))))

def under (tail : Tail s t) (h : Proof Δ (head s t x y u v)) (i d : Term n) :
    Proof Δ (aligned (.binary .add x d) (.binary .add y d)
      (.ternary (underBinders s) i d u) (.ternary (underBinders t) i d v)) := by
  refine casesOf (P := Internal.lower i d) (Q := upper i d) (Internal.compare i d) ?_ ?_
  · have e : Proof (Internal.lower i d :: Δ) (Internal.lower i d) := assumeEq
    exact move (addComm d x) (addComm d y) (Rename.freeSlot s u e).symmEq (Rename.freeSlot t v e).symmEq
      (plus d (atIndex tail (PRA.under _ h) (.binary .sub i d)))
  · have e : Proof (upper i d :: Δ) (upper i d) := assumeEq
    exact equal ((Rename.fixedSlot s u e).eqTrans (Rename.fixedSlot t v e).symmEq)

def coord (tail : Tail s t)
    (h : Proof Δ (head s t x y (.unary .rightCode u) (.unary .rightCode v)))
    (l : Proof Δ (.eq (Rename.depth u r) d)) (z : Proof Δ (.eq (Rename.depth v r) d)) (i : Term n) :
    Proof Δ (aligned (.binary .add x d) (.binary .add y d)
      (Rename.act s u r i) (Rename.act t v r i)) :=
  move (.refl _) (.refl _)
    (mapThree (underBinders s) (.refl i) l.symmEq (.refl _))
    (mapThree (underBinders t) (.refl i) z.symmEq (.refl _)) (under tail h i d)

def instTail : Tail instantiateIndex instantiateIndex := by
  intro m Γ i a b
  have e := (Inst.indexEq (Δ := Γ) (.unary .succ i) a).eqTrans (succBranch _ _ _)
  exact e.eqTrans ((Inst.indexEq _ b).eqTrans (succBranch _ _ _)).symmEq

def instHead (x y : Term n) : Proof Δ (head instantiateIndex instantiateIndex x y x y) :=
  direct ((Inst.indexEq .zero x).eqTrans (zeroBranch _ _)).symmEq
    ((Inst.indexEq .zero y).eqTrans (zeroBranch _ _)).symmEq

end TreeScan.Align
end TimeTravelZF.Aux.Replay.Numeric.Internal
