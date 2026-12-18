import TimeTravelZF.BoundaryCutCheck
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

open ObjectWalk.DiagonalRead (accepts)
variable {k i : Nat} {R : Formula n}

def interior (k : Nat) := Aux.Replay.lower (manuscript k).erase (pages k)
def stock (k : Nat) := Stock.sourceStock ++ Stock.collect (manuscript k).erase (pages k)

theorem checkedInterior (k : Nat) : (interior k).check 0 0 (pages k) = true :=
  Aux.Replay.lower_checked (manuscript k).checked (pagesScoped k)

theorem stockValid (k : Nat) : Stock.Valid (stock k) :=
  Stock.append Stock.sourceValid (Stock.collectValid (manuscript k).checked)

theorem stockCovers (k : Nat) : Stock.Covered (stock k) (interior k) (pages k) :=
  (Stock.lowerCovered _ _ _).mpr (fun _ h => List.mem_append.mpr (.inr h))

def fixedCase (k : Nat) (x g : Term n) :=
  Formula.conj (.eq x (bookRoot k)) (.eq g (bookContext k))

def fixedElim (ok : Proof Δ (enabled (exactBook k) (scanRules k) x g)) :
    Proof Δ (fixedCase k x g) := by
  let ys := input x (.unary (scan (scanRules k)) (lhs x)) (.unary (scan (scanRules k)) (rhs x))
  have eq : Proof Δ (.eq x (bookRoot k)) :=
    .conjLeft (gateElim (c := constNat 3 1) (currentEq _ _ _)
      (unaryComp lowerCode _ ys (ClosedUse.constEq (bookProgram k) ys)) (.conjRight ok))
  exact .conjIntro eq ((Proof.conjLeft ok).symmEq.eqTrans
    ((contextEq x).symmEq.eqTrans ((mapOne contextOf eq).eqTrans
      ((contextEq _).eqTrans (rootContext k)))))

def keepCase (k i : Nat) (x g : Term n) :=
  Formula.conj (.eq x (unaryCell 1 (argument x) g (lhs x)))
    (.conj (Keep.included g i (argument x)) (checked k (lhs x) (argument x)))

def keepElim (w : Proof Δ (WidthScan.valid x .zero))
    (ok : Proof Δ (enabled (Keep.rule i) (scanRules k) x g)) : Proof Δ (keepCase k i x g) := by
  have h := Keep.elim ok
  have t := Proof.conjRight h
  have v := WidthScan.keepPart (WidthScan.change (.conjLeft h) (.refl _) w)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft t) (.conjIntro (.conjRight t) v))

def cutCase (k : Nat) (x g : Term n) :=
  Formula.conj (.eq x (cutCell (argument x) g (lhs x) (rhs x)))
    (.conj (accepts .zero (argument x)) (.conj (checked k (lhs x) (push (argument x) g))
      (checked k (rhs x) (deniedCtx (argument x) g))))

def cutChildren (w : Proof Δ (WidthScan.valid x .zero))
    (ok : Proof Δ (enabled cutRule (scanRules k) x g)) : Proof Δ (cutCase k x g) := by
  have h := cutElim (rule := scanRules k) (x := x) (g := g) (.conjLeft ok) (.conjRight ok)
  have v := WidthScan.cutParts (WidthScan.change (.conjLeft h) (.refl _) w)
  have t := Proof.conjRight h
  have u := Proof.conjRight v
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft v) (.conjIntro
    (.conjIntro (.conjLeft t) (.conjLeft u)) (.conjIntro (.conjRight t) (.conjRight u))))

def dispatch (ok : Proof Δ (checked k x g))
    (old : Proof Δ (.imp (certified x g) R))
    (book : Proof Δ (.imp (fixedCase k x g) R))
    (keep : ∀ i, 1 ≤ i → i ≤ 2 → Proof Δ (.imp (keepCase k i x g) R))
    (cut : Proof Δ (.imp (cutCase k x g) R)) : Proof Δ R := by
  have w := Proof.conjRight ok
  have prev : Proof Δ (.imp (enabled Library.legacy (scanRules k) x g) R) := by
    apply Proof.impIntro
    have h : Proof (enabled Library.legacy (scanRules k) x g :: Δ)
        (enabled Library.legacy (scanRules k) x g) := .logical (.premise .zero)
    exact .impElim (PRA.under _ old) (.conjIntro (enter
      ((Library.legacyEq _ _ _).symmEq.eqTrans (.conjRight h)) (.conjLeft h)) (PRA.under _ w))
  have fixedStep : Proof Δ (.imp (enabled (exactBook k) (scanRules k) x g) R) :=
    .impIntro (.impElim (PRA.under _ book) (fixedElim (.logical (.premise .zero))))
  have wk (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 2) :
      Proof Δ (.imp (enabled (Keep.rule i) (scanRules k) x g) R) :=
    .impIntro (.impElim (PRA.under _ (keep i lo hi))
      (keepElim (PRA.under _ w) (.logical (.premise .zero))))
  have last : Proof Δ (.imp (enabled cutRule (scanRules k) x g) R) :=
    .impIntro (.impElim (PRA.under _ cut) (cutChildren (PRA.under _ w) (.logical (.premise .zero))))
  have combine (a b : Program 3) (l : Proof Δ (.imp (enabled a (scanRules k) x g) R))
      (r : Proof Δ (.imp (enabled b (scanRules k) x g) R)) :
      Proof Δ (.imp (enabled (eitherP a b) (scanRules k) x g) R) :=
    .impIntro (alternative (.logical (.premise .zero)) (PRA.under _ l) (PRA.under _ r))
  exact alternative (rootEnabled (.conjLeft ok)) prev (combine _ _ fixedStep
    (combine _ _ (wk 1 (by decide) (by decide)) (combine _ _ (wk 2 (by decide) (by decide)) last)))
end TimeTravelZF.Inaccessible.Theory.Compile
