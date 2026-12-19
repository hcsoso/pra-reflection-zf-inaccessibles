import TimeTravelZF.BoundaryTILiteralRows
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement

def foldStep (bs : List Book) : Program 3 :=
  Transfer.compile (.proj 1) (stepPair.full.apply₂ (.proj 0) (context (.proj 1) bs)) bs

def advanceAll (bs : List Book) (j : Fin bs.length)
    (eq : (bs.get j).bad = successorBody.exN)
    (q : Program 3) {i g d : Term n}
    (bound : Proof Δ (Internal.lower d (.numeral 2)))
    (l : Proof Δ (present g (rep i 0)))
    (r : Proof Δ (present g (val (form (Rows.successor 1 0)))))
    (s : Proof Δ (present g (tagTerm 8 (rep (.unary .succ i) 1)))) :
    Proof Δ (Transfer.checked (extend (steps q) bs) d (.ternary (foldStep bs) i g .zero) g) := by
  let rules := stepRules q
  have cut := retain rules.cut bs
  have paths : ObjectRules (extend (steps q) bs) :=
    ⟨cut,retain rules.clash bs,retain rules.inst bs⟩
  have f := Transfer.find (Δ := Δ) bs j g
  rw [eq] at f
  have neg : Proof Δ (head successorBody (assumeAll g bs)) :=
    member (mapTwo .nodeCode (.refl (.numeral 8)) (Encode.tag 11 (Encode.ident (form successorBody)))) f
  have out := advance paths (retain (.second (.second (.first .here))) bs)
    (retain (.first .here) bs) bound neg (carry bs l) (carry bs r) (carry bs s)
  let xs := input i g .zero
  have ctx : Proof Δ (.eq (.app (.proj 1) xs) g) := .equation (.proj 1 xs)
  have e := binaryComp stepPair.full (.proj 0) _ xs (.equation (.proj 0 xs)) (contextAt bs ctx)
  exact Transfer.run bs (position (steps q) bs) cut ctx
    (.conjIntro (TreeScan.transport e (.refl _) (.conjLeft out))
      (WidthScan.change e.symmEq (.refl _) (.conjRight out)))

def advanceLaw (q : Program 3) (i g d : Term n) :=
  Formula.imp (Internal.lower d (.numeral 2)) (.imp (present g (rep i 0))
    (.imp (present g (val (form (Rows.successor 1 0))))
    (.imp (present g (tagTerm 8 (rep (.unary .succ i) 1)))
      (Transfer.checked (extend (steps q) transferBooks) d
        (.ternary (foldStep transferBooks) i g .zero) g))))

def advanceInPRA (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (advanceLaw q (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  unfold advanceLaw
  repeat apply Proof.impIntro
  exact advanceAll transferBooks ⟨2,by decide⟩ rfl q
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
