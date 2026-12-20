import TimeTravelZF.CertificateRecoverEndpoints

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Assembly Walk Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Pattern (expr extend)
variable {Δ : List (Formula 2)} {w x : Term 2}

def amountShift (k : Nat) (w x : Term 2) (d j : Nat) (le : j ≤ d) :
    Proof Δ (.eq (Action.term .shift (.numeral j) (Layout.amount k (RootCode.root w x d)))
      (Layout.amount k (RootCode.root w x (d+1)))) :=
  unary .shift (.numeral (program .succ))
    (unary .shift (.numeral (program .succ))
      (unary .shift (Layout.symbol k) (rootShift w x d j le)))

def priceLift (k : Nat) (w x : Term 2) (d : Nat) :
    Proof Δ (.eq (Maximal.liftBudget (Layout.amount k (RootCode.root w x d)))
      (Layout.amount k (RootCode.root w x (d+1)))) :=
  (Action.shiftTerm _ _).eqTrans (amountShift k w x d 0 (Nat.zero_le d))

def application (f : Program 2) (x y : Term 2) :=
  appCode (.numeral 2) (.numeral (program f)) (cons x (cons y .zero))

def unit : Term 2 := expr (Standard.noSlots 0) .one

def compactUnit : Proof Δ (.eq unit (.numeral TI.unitCode)) := by
  let f := program .succ
  let z := Base.Equations.literal
  have a := Maximal.pairLiteral (Δ := Δ) z 0 (Standard.zero Standard.noSlots).symmEq (.refl _)
  have b := Maximal.pairLiteral f (node z 0) (.refl _) a
  have c := Maximal.pairLiteral 1 (node f (node z 0)) (.refl _) b
  exact (Maximal.pairLiteral 1 (node 1 (node f (node z 0))) (.refl _) c).symmEq

def priceAt (k : Nat) (i : Term 3) (j : Term 3) :=
  (History.header (Launch.root k i j)).budget

def implication (k : Nat) (f : Program 2) :
    Proof [] (.imp (.eq (.binary f (priceAt k (.var 1) (.var 2)) (.var 0)) .one)
      (.eq (.binary f (Launch.limit (.var (n := 3) 1)) (.var 0)) .one)) :=
  .impIntro ((mapTwo f (Launch.readRoot k (.var 1) (.var 2)).budget.symmEq (.refl _)).eqTrans
    (.logical (.premise .zero)))

def later (k : Nat) (w x : Term 2) (d : Nat) : Pattern.Slots 2 2 :=
  fun i => pair k w x (d+i)

theorem widthAdd (w : Term 2) (d i : Nat) :
    Pattern.width (Pattern.width w d) i = Pattern.width w (d+i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (Term.unary .succ) ih

def laterOk (k : Nat) (w x : Term 2) (d : Nat) :
    Standard.Admissible Δ (later k w x d) (Pattern.width w d) where
  valid i j := by
    rw [widthAdd]
    exact (pairOk k w x).valid (d+i) j
  stable := by
    have v := (pairOk (Δ₂ := Δ) k w x).stable
    exact ⟨fun i j h => v.shift (d+i) j (by omega),
      fun i j h => v.subst (d+i) j (by omega)⟩

def rawLegal (k : Nat) (w x : Term 2) (d : Nat) (f : Program 2) :=
  equals (application f (expr (extend (later k w x d) 0) (priceAt k (.var 1) (.var 2)))
    Recover.fresh) unit

def reprice (k : Nat) (w x : Term 2) (d : Nat) (L : HistoryInduction.Language)
    (G : Ambient Δ (.unary .succ (Pattern.width w d))) :
    Row Δ (.unary .succ (Pattern.width w d)) (G.tail 0)
      (arrow (rawLegal k w x d L.legal)
        (Maximal.admissible L (Layout.amount k (RootCode.root w x d)))) := by
  have v := laterOk (Δ := Δ) k w x d
  let s : Standard.Admissible Δ (extend (later k w x d)) (.unary .succ (Pattern.width w d)) :=
    ⟨Pattern.extendOk v.valid,v.stable.push⟩
  let r := Standard.reuse s G (implication k L.legal)
  have e := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (Proof.refl (Δ := Δ) (Term.one (n := 2)))
    (mapTwo .nodeCode (.refl (.numeral (program .succ)))
      (mapTwo .nodeCode (priceLift k w x d).symmEq (.refl .zero))))
  have q := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl (.numeral 2))
    (mapTwo .nodeCode (.refl (.numeral (program L.legal)))
      (mapTwo .nodeCode e (.refl (cons Recover.fresh .zero)))))
  exact Row.cast r (pairMove 3 (.refl (rawLegal k w x d L.legal)) (pairMove 1 q compactUnit))

end TimeTravelZF.Arithmetic.Certificate.Template.Root
