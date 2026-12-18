import TimeTravelZF.BoundaryBook
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

/-- The additional fixed tree is tested by exact address. Keep tests
must separately verify every formula of its two-element context. -/
def exactBook (k : Nat) : Program 3 :=
  gate current (lowerCode.apply₁ (ClosedUse.constant (bookProgram k))) (constNat 3 1)

def scanRules (k : Nat) := eitherP Library.legacy
  (eitherP (exactBook k) (eitherP (Keep.rule 1) (eitherP (Keep.rule 2) cutRule)))

def matchesBook (k : Nat) (l r : Term n) :
    Proof Δ (.eq (.ternary (exactBook k) (bookRoot k) l r) .one) :=
  gateIntro (currentEq _ l r)
    (unaryComp lowerCode _ _ (ClosedUse.constEq (bookProgram k) _)) (.refl _) (oneEq _)

def bookChecked (k : Nat) : Proof Δ (provesAt (scanRules k) (bookRoot k) (bookContext k)) := by
  have path : Includes (exactBook k) (scanRules k) := .second (.first .here)
  exact enter ((atLive _ (Library.lowerLive (bookRaw k))).eqTrans
    (path.apply (matchesBook k _ _))) (rootContext k)

def checked (k : Nat) (x g : Term n) :=
  Formula.conj (provesAt (scanRules k) x g) (WidthScan.valid x .zero)

def preserve (k : Nat) (ok : Proof Δ (certified x g)) : Proof Δ (checked k x g) := by
  have parts := recover (Proof.conjLeft ok)
  have src := Proof.conjRight parts
  have path : Includes Library.legacy (scanRules k) := .first .here
  exact .conjIntro (enter ((atLive _ (liveOf src)).eqTrans
    (path.apply ((Library.legacyEq _ _ _).eqTrans src))) (.conjLeft parts)) (.conjRight ok)

variable {k : Nat}

def includeOne (h : Proof Δ (present g a)) (ok : Proof Δ (checked k x (push a .zero))) :
    Proof Δ (checked k (unaryCell 1 (push a .zero) g x) g) :=
  .conjIntro (Keep.intro (.second (.second (.first .here)))
    (Keep.cons (m := 0) h (.refl _)) (.conjLeft ok)) (WidthScan.keep (.conjRight ok))

def includeTwo (h : Proof Δ (present g a)) (j : Proof Δ (present g b))
    (ok : Proof Δ (checked k x (push a (push b .zero)))) :
    Proof Δ (checked k (unaryCell 1 (push a (push b .zero)) g x) g) :=
  .conjIntro (Keep.intro (.second (.second (.second (.first .here))))
    (Keep.cons (m := 1) h (Keep.cons (m := 0) j (.refl _))) (.conjLeft ok))
    (WidthScan.keep (.conjRight ok))

def join (left : Proof Δ (checked k l (push (asserted k) g)))
    (right : Proof Δ (checked k r (deniedCtx (asserted k) g))) :
    Proof Δ (checked k (cutCell (asserted k) g l r) g) :=
  .conjIntro (TreeScan.cut (.second (.second (.second (.second .here))))
    (.conjLeft left) (.conjLeft right))
    (WidthScan.cut (WidthScan.Compiler.quotedForm (assumption k)
      (assumptionFits k).1 (fitOfGap (zeroAdd .zero))) (.conjRight left) (.conjRight right))

end TimeTravelZF.Inaccessible.Theory.Compile
