import TimeTravelZF.TripRotate

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def size (g : Term n) := Term.unary Lists.size g

def endLaw : Law where
  claim g x _ := .conj (.eq (size (snoc g x)) (.unary .succ (size g)))
    (slot (snoc g x) (size g) x)
  free _ _ _ := .conj (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [size,snoc,push,slot,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]

def endRules : endLaw.Rules where
  nil x _ := .conjIntro
    ((mapOne Lists.size (snocNil x)).eqTrans (sizeCons _ _))
    ((mapTwo Lists.lookup (snocNil x) sizeNil).eqTrans (lookupFirst _ _))
  cons := by
    intro k Γ y g x z ih
    have len : Proof Γ (.eq (size (snoc g x)) (.unary .succ (size g))) := .conjLeft ih
    have last : Proof Γ (slot (snoc g x) (size g) x) := .conjRight ih
    have e := snocCons (Δ := Γ) y g x
    exact .conjIntro ((mapOne Lists.size e).eqTrans ((sizeCons _ _).eqTrans
      (mapOne .succ (len.eqTrans (sizeCons _ _).symmEq))))
      ((mapTwo Lists.lookup e (sizeCons _ _)).eqTrans
        ((lookupSame (dropCons _ _ _)).eqTrans last))

def mates (h : Proof Δ (.eq (history d) (snoc (history a) y)))
    (roof : Proof Δ (.eq (fst d) .one)) : Proof Δ (companion y a d) := by
  let ys := input y a d
  have arg : Proof Δ (.eq (.app (.proj 0) ys) y) := .equation (.proj 0 ys)
  have key : Proof Δ (.eq (.app (.proj 1) ys) a) := .equation (.proj 1 ys)
  have mark : Proof Δ (.eq (.app (.proj 2) ys) d) := .equation (.proj 2 ys)
  have top := (unaryComp .leftCode _ ys mark).eqTrans roof
  have prev := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys key))
  have next := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys mark))
  have both := (binaryComp Lists.sameSet _ _ ys (next.eqTrans h)
    (binaryComp .nodeCode _ _ ys arg prev)).eqTrans (rotate _ _)
  exact Orient.selectYes (v := .zero 3) top both

/-- Order matters for the final lookup, even though the companion
test itself compares sets. -/
structure Marker (Δ : List (Formula n)) (y j a d : Term n) where
  keyRoof : Proof Δ (.eq (fst a) .one)
  markRoof : Proof Δ (.eq (fst d) .one)
  length : Proof Δ (.eq (size (history a)) j)
  last : Proof Δ (.eq (history d) (snoc (history a) y))

def Marker.read (h : Marker Δ y j a d) :
    Proof Δ (.conj (.eq (size (history d)) (.unary .succ j)) (slot (history d) j y)) := by
  have ok := endLaw.prove (Δ := Δ) endRules (history a) y .zero
  exact .conjIntro ((mapOne Lists.size h.last).eqTrans
    ((Proof.conjLeft ok).eqTrans (mapOne .succ h.length)))
    ((mapTwo Lists.lookup h.last h.length.symmEq).eqTrans (.conjRight ok))

def Marker.ready (h : Marker Δ y j a d)
    (key : Proof Δ (slot (dots s) y a)) (mark : Proof Δ (slot (dots s) t d))
    (past : Proof Δ (slot (fst s) (stamp d) u)) (pivot : Proof Δ (slot (fst u) j v))
    (paid : Proof Δ (nonzeroTerm (credit a))) (full : Proof Δ (.eq (credit v) N))
    (refl : Proof Δ (same s y y)) : Return Δ N s y t j a d u v y :=
  ⟨key,mark,mates h.last h.markRoof,h.keyRoof,past,.conjLeft h.read,pivot,
    .conjRight h.read,paid,full,refl⟩

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
