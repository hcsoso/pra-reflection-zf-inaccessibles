import TimeTravelZF.TripCarry

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def cat (g h : Term n) := Term.binary Lists.append g h
def drop (j g : Term n) := Term.binary Lists.drop j g

def catNil (h : Term n) : Proof Δ (.eq (cat .zero h) h) :=
  (extendEq h _).symmEq.eqTrans (extendNil _)

def catCons (x g h : Term n) : Proof Δ (.eq (cat (push x g) h) (push x (cat g h))) :=
  (extendEq h _).symmEq.eqTrans ((extendCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (extendEq h g)))

def suffixLaw : Law where
  claim g h i := .eq (drop (plus (size g) i) (cat g h)) (drop i h)
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [Formula.subst,drop,plus,size,cat,Term.subst_binary,Term.subst_unary]

def suffixRules : suffixLaw.Rules where
  nil h i := mapTwo Lists.drop ((mapTwo .add sizeNil (.refl i)).eqTrans (zeroAdd i)) (catNil h)
  cons x g h i ih := (mapTwo Lists.drop ((mapTwo .add (sizeCons x g) (.refl i)).eqTrans
      (succAdd _ _)) (catCons x g h)).eqTrans ((dropCons _ _ _).eqTrans ih)

def suffixSlot (g : Term n) (h : Proof Δ (slot a j b)) :
    Proof Δ (slot (cat g a) (plus (size g) j) b) :=
  (lookupSame (suffixLaw.prove suffixRules g a j)).eqTrans h

def slotCell (h : Proof Δ (slot a j b)) : Proof Δ (.eq (drop j a) (push b (tl (drop j a)))) := by
  let t := drop j a
  have live : Proof Δ (nonzeroTerm t) := by
    refine .impIntro ?_
    have z : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    have fail := (lookupOpen (Δ := .eq t .zero :: Δ) a j).eqTrans
      ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
    exact .impElim (.succNotZero b) ((PRA.under _ h.symmEq).eqTrans fail)
  have cell := PairRange.nonempty live
  have head := (Env.atCons (x := hd t) (y := tl t) (i := j) (t := a) cell.symmEq).symmEq.eqTrans
    ((Env.read _ _).eqTrans ((mapOne .pred h).eqTrans (predSucc _)))
  exact cell.symmEq.eqTrans (mapTwo .nodeCode head (.refl _))

def cellSlot (e : Proof Δ (.eq (drop j a) (push b c))) : Proof Δ (slot a j b) :=
  (lookupSame (e.eqTrans (dropZero _).symmEq)).eqTrans (lookupFirst _ _)

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
