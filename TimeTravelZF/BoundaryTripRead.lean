import TimeTravelZF.BoundaryTicks
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace TripRead
open TreeScan.Travel
variable {z d u v w : Term n} {xs : Fin 3 → Term n} {f q : Program 3}

def atSlot (d i : Term n) := Term.unary .pred (.binary Lists.lookup d i)

def read (e : Proof Δ (.eq (.app f xs) (.binary Lists.lookup d i)))
    (h : Proof Δ (nonzeroTerm (.app (Require f q) xs))) :
    Proof Δ (slot d i (atSlot d i)) × Proof Δ (nonzeroTerm (.app q xs)) := by
  have step := guardStep e h
  exact ⟨.impElim (zeroCases _) step.1,step.2⟩

def both (h : Proof Δ (.eq (.app (andP f q) xs) .one)) :
    Proof Δ (.eq (.app f xs) .one) × Proof Δ (.eq (.app q xs) .one) := by
  have e := (require (f := f) (q := q) (xs := xs) (liveEq h.symmEq (.succNotZero _))).1
  exact ⟨e,(Orient.selectYes (v := Code.no) e (.refl _)).symmEq.eqTrans h⟩

def equality (a : Proof Δ (.eq (.app f xs) x)) (b : Proof Δ (.eq (.app q xs) y))
    (h : Proof Δ (.eq (.app (equalP f q) xs) .one)) : Proof Δ (.eq x y) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  exact .impElim (Orient.equalNo (PRA.under _ a) (PRA.under _ b) (.logical (.premise .zero)))
    (PRA.under _ h)

def getDot (s x : Term n) := atSlot (dots s) x
def pageAt (s t : Term n) := atSlot (fst s) (Travel.stamp (getDot s t))
def pivotAt (s t j : Term n) := atSlot (fst (pageAt s t)) j
def imageAt (s t j : Term n) := atSlot (history (getDot s t)) j

def guards (live : Proof Δ (nonzeroTerm (.ternary Trip.program N s (fields x z y t j)))) :
    Guards Δ N s x z y t j (getDot s x) (getDot s z) (getDot s y) (getDot s t)
      (pageAt s t) (pivotAt s t j) (imageAt s t j) := by
  let ys := input N s (fields x z y t j)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) s) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields x z y t j)) := .equation (.proj 2 ys)
  have hx := firstField f
  have hz := firstField (secondField f)
  have hy := firstField (secondField (secondField f))
  have ht := firstField (secondField (secondField (secondField f)))
  have hj := secondField (secondField (secondField (secondField f)))
  have archive := unaryComp .leftCode _ ys hs
  have now := unaryComp .rightCode _ ys hs
  have ds := unaryComp .leftCode _ ys now
  have key := binaryComp Lists.lookup _ _ ys ds hx
  have upper := binaryComp Lists.lookup _ _ ys ds hz
  have first := binaryComp Lists.lookup _ _ ys ds hy
  have mark := binaryComp Lists.lookup _ _ ys ds ht
  have ka := read key live
  have kb := read upper ka.2
  have kc := read first kb.2
  have kd := read mark kc.2
  have ha := unaryComp .pred _ ys key
  have hb := unaryComp .pred _ ys upper
  have hc := unaryComp .pred _ ys first
  have hd := unaryComp .pred _ ys mark
  have check := require kd.2
  have mates := both check.1
  have mates' := both mates.1
  have tick := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys hd)
  have hist := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys hd))
  have past := binaryComp Lists.lookup _ _ ys archive tick
  have hu := unaryComp .pred _ ys past
  have pivot := binaryComp Lists.lookup _ _ ys (unaryComp .leftCode _ ys hu) hj
  have image := binaryComp Lists.lookup _ _ ys hist hj
  have ku := read past check.2
  have kv := read pivot ku.2
  have kw := read image kv.2
  have last := both (require kw.2).1
  have pay := (requirePos (q := Code.yes) (credential ha) (liveEq last.1.symmEq (.succNotZero _))).1
  have final := both last.2
  have hv := unaryComp .pred _ ys pivot
  have hw := unaryComp .pred _ ys image
  have rel := unaryComp .leftCode _ ys (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys now))
  exact ⟨ka.1,kb.1,kc.1,kd.1,
    (ternaryComp Lists.companionTest _ _ _ ys hx ha hb).symmEq.eqTrans mates'.1,
    (unaryComp .leftCode _ ys hc).symmEq.eqTrans mates'.2,
    (ternaryComp Lists.companionTest _ _ _ ys hy hc hd).symmEq.eqTrans mates.2,
    ku.1,kv.1,kw.1,pay,equality (credential hv) hn final.1,
    (binaryComp Lists.member _ _ ys rel (binaryComp .pairCode _ _ ys hw hx)).symmEq.eqTrans final.2⟩
end TripRead

end TimeTravelZF.Inaccessible.Deduction.Sequence
