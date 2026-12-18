import TimeTravelZF.BoundaryPull
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def offsetLaw : Law where
  claim g k i := .imp (Travel.sub g (Grid.indices i))
    (Travel.sub (shift g k) (Grid.indices (plus k i)))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [Travel.sub,shift,Grid.indices,plus,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_one]

def offsetRules : offsetLaw.Rules where
  nil k i := .impIntro ((mapTwo Lists.included (shiftNil k) (.refl _)).eqTrans (subNil _))
  cons := by
    intro n Γ x g k i ih
    let P := Travel.sub (Source.cell x g) (Grid.indices i)
    have h := uncons (Δ := P :: Γ) (x := x) (a := g) (v := Grid.indices i) assumeEq
    have head := Grid.indexMem (Grid.offset k (Color.indexBound (.conjLeft h)))
    have tail := Proof.impElim (PRA.under P ih) (.conjRight h)
    exact .impIntro ((mapTwo Lists.included (shiftCons x g k) (.refl _)).eqTrans (subCons head tail))

def carryBefore (k c : Term n) (ok : Proof Δ (before i a)) :
    Proof Δ (before (plus k i) (Travel.copy a k c)) :=
  (mapTwo Lists.included (carried a k c).hist (.refl _)).eqTrans
    (.impElim (offsetLaw.prove offsetRules (Travel.history a) k i) ok)

def combine (g d c : Term n) := cat g (mapped carryDot d (pair (Travel.size g) c))
def diff (g i : Term n) := Term.binary .sub i (Travel.size g)

def back (hit : Proof Δ (slot (combine g d c) i b))
    (high : Proof Δ (Internal.lower i (Travel.size g))) :
    Proof Δ (slot d (diff g i) (Env.get d (diff g i))) ×
    Proof Δ (.eq b (Travel.copy (Env.get d (diff g i)) (Travel.size g) c)) := by
  let f := pair (Travel.size g) c
  have j := (mapTwo Lists.lookup (.refl (combine g d c)) high).eqTrans hit
  have e := lookupSame (suffixLaw.prove (Δ := Δ) suffixRules g (mapped carryDot d f) (diff g i))
  have atMap : Proof Δ (slot (mapped carryDot d f) (diff g i) b) := e.symmEq.eqTrans j
  have old := Inputs.available (g := d) (i := diff g i)
    (replaceBound (View.mappedSize carryDot d f) (.refl _) (Grid.inside atMap))
  exact ⟨old,(Inputs.value atMap).symmEq.eqTrans (Inputs.value (mappedSlot carryDot f old))⟩

def front (hit : Proof Δ (slot (combine g d c) i b)) (lt : Proof Δ (Inputs.inRange g i)) :
    Proof Δ (slot g i b) := by
  have old := Inputs.available lt
  have e := (Inputs.value (Birth.old (mapped carryDot d (pair (Travel.size g) c)) old)).symmEq.eqTrans
    (Inputs.value hit)
  exact old.eqTrans (mapOne .succ e)

def moveBefore (idx : Proof Δ (.eq i j)) (dot : Proof Δ (.eq a b)) (ok : Proof Δ (before j b)) :
    Proof Δ (before i a) :=
  (mapTwo Lists.included (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode dot)))
    (mapOne Lists.indices idx)).eqTrans ok

def combineEarly (c : Term n) (left : Proof Δ (earlier g)) (right : Proof Δ (earlier d)) :
    Proof Δ (earlier (combine g d c)) := by
  refine earlierBuild fun {P i} lt => ?_
  let k := Travel.size g
  have hit := Inputs.available lt
  refine casesOf (P := Internal.lower i k) (Q := upper i k) (Internal.compare i k) ?_ ?_
  · let Q := Internal.lower i k
    have h := back (PRA.under Q hit) assumeEq
    exact moveBefore (j := plus k (diff g i)) (Proof.symmEq assumeEq) h.2
      (carryBefore k c (earlierRead (PRA.under Q (PRA.under P right)) h.1))
  · let Q := upper i k
    exact earlierRead (PRA.under Q (PRA.under P left))
      (front (PRA.under Q hit) (PairRange.strictBound assumeEq))
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
