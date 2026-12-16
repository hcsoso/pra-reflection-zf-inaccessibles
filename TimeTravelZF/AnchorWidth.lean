import TimeTravelZF.RoofChain

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def sizeLaw (f : Program 2) : Law where
  claim g h p := .conj (.eq (size (cat g h)) (plus (size g) (size h)))
    (.eq (size (mapped f g p)) (size g))
  free _ _ _ := .conj (.eq _ _) (.eq _ _)
  subst := by intros; simp only [Formula.subst,cat,plus,size,mapped,Term.subst_binary,Term.subst_unary]

def sizeRules (f : Program 2) : (sizeLaw f).Rules where
  nil h p := .conjIntro ((mapOne Lists.size (catNil h)).eqTrans
    ((mapTwo .add sizeNil (.refl (size h))).eqTrans (zeroAdd _)).symmEq)
    (mapOne Lists.size (mappedNil f p))
  cons := by
    intro n Γ x g h p ih
    have rhs := (mapTwo (Δ := Γ) .add (sizeCons x g) (.refl (size h))).eqTrans (succAdd _ _)
    exact .conjIntro ((mapOne Lists.size (catCons x g h)).eqTrans ((sizeCons _ _).eqTrans
      ((mapOne .succ (.conjLeft ih)).eqTrans rhs.symmEq)))
      ((mapOne Lists.size (mappedCons f x g p)).eqTrans ((sizeCons _ _).eqTrans
        ((mapOne .succ (.conjRight ih)).eqTrans (sizeCons _ _).symmEq)))

def countTrip (s a d u v j z : Term n) :
    Proof Δ (.eq (count (result s a d u v j z)) (plus (width u) (count s))) := by
  have len := Proof.conjLeft ((sizeLaw carryDot).prove (Δ := Δ) (sizeRules _) (fst u)
    (carriedList s u a) .zero)
  have moved := Proof.conjRight ((sizeLaw carryDot).prove (Δ := Δ) (sizeRules _) (dots s)
    .zero (pair (width u) (cap a)))
  exact (mapOne Lists.size (resultDots _ _ _ _ _ _ _)).eqTrans
    (len.eqTrans (mapTwo .add (.refl _) moved))

def mapLaw (f : Program 2) : Law where
  claim g p y := .imp (mem g y) (mem (mapped f g p) (.binary f y p))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by intros; simp only [mem,mapped,Formula.subst,Term.subst_binary,Term.subst_one]

def mapRules (f : Program 2) : (mapLaw f).Rules where
  nil _ j := .impIntro (.absurd (.impElim (nilFalse j) assumeEq))
  cons := by
    intro m Γ x g p y ih
    refine .impIntro (changeMem (mappedCons f x g p) ?_)
    refine splitMem (x := x) (g := g) (a := y) assumeEq (.impIntro ?_) (.impIntro ?_)
    · exact (mapTwo Lists.member (.refl _) (mapTwo f
        (Proof.symmEq assumeEq) (.refl p))).eqTrans (memHead _ _)
    · exact memTail _ (.impElim (PRA.under _ (PRA.under _ ih)) assumeEq)

def shiftPair : Program 2 :=
  pairCode.apply₂ (add.apply₂ (.proj 1) (leftCode.apply₁ (.proj 0)))
    (add.apply₂ (.proj 1) (rightCode.apply₁ (.proj 0)))

def shiftMem (m : Term n) (h : Proof Δ (mem g (pair i j))) :
    Proof Δ (mem (.binary shiftedEdges g m) (pair (plus m i) (plus m j))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases m Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) m) := .equation (.proj 1 ys)
  have eq := binaryComp .pairCode _ _ ys (binaryComp .add _ _ ys q
    ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)))
    (binaryComp .add _ _ ys q ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)))
  exact (mapTwo Lists.member (.refl _) eq.symmEq).eqTrans
    (.impElim ((mapLaw shiftPair).prove (mapRules _) g m (pair i j)) h)

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
