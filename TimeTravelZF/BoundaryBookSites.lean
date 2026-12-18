import TimeTravelZF.BoundaryBookReplay
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

namespace TowerReplay
open TreeScan.Library (Site Reach paths descend advance)
open TreeScan.Library.Encode (code val)
variable {k : Nat} {s z : Site} {bs : List Bool} {R : Formula n}


theorem covered {es : List Stock.Entry} (path : Reach s bs z)
    (h : Stock.Covered es s.tree s.gamma) : Stock.Covered es z.tree z.gamma := by
  induction path with
  | here => exact h
  | left _ ih => exact ih (fun e m => h e (List.mem_append.mpr (.inl m)))
  | right _ ih => exact ih (fun e m => h e (List.mem_append.mpr (.inr m)))
  | keep _ ih | unpack _ ih | num _ ih | obj _ ih => exact ih h

theorem siteCovered (path : Reach (start k) bs z) : Stock.Covered (stock k) z.tree z.gamma :=
  covered path (stockCovers k)

theorem arithmeticEntry (path : Reach (start k) bs z) (h : Stock.arithmetic z.tree = true) :
    let e : Stock.Entry := ⟨z.tree,z.gamma⟩
    e ∈ stock k ∧ e.valid := by
  have m : (⟨z.tree,z.gamma⟩ : Stock.Entry) ∈ stock k := by
    apply siteCovered path
    cases z with
    | mk t o m Γ =>
      cases t <;> simp_all only [Stock.arithmetic, Bool.false_eq_true, Stock.collect,
        ite_true, List.mem_singleton]
  exact ⟨m,stockValid k _ m⟩

def ready (k : Nat) (x g d : Term n) :=
  Formula.conj (provesAt (rules k) x g) (WidthScan.valid x d)

def atDepth {d : Term n} (path : Reach (start k) bs z)
    (depth : Proof Δ (Internal.lower d (.numeral z.objs))) :
    Proof Δ (ready k (code z) (val (Source.Quote.contextP z.gamma)) d) :=
  .conjIntro (accept path) (WidthScan.Compiler.book z.tree z.gamma (path.valid (valid k)).2 depth)

def siteReady (path : Reach (start k) bs z) :
    Proof Δ (ready k (code z) (val (Source.Quote.contextP z.gamma)) (.numeral z.objs)) :=
  atDepth path (Raise.numeralLe _ _ (Nat.le_refl _))

def prepared (ok : Proof Δ (checked k x g)) : Proof Δ (ready k x g .zero) :=
  .conjIntro (fromCut ok) (.conjRight ok)

def refutationReady (k : Nat) : Proof (n := 0) [] (.all (.imp
    (.eq (.unary (refute (k+1)) (.var 0)) .one)
    (ready k (.unary (refutationCut k) (.var 0)) (base k) .zero))) :=
  .allIntro (.impIntro (prepared (checkRefutationCut k assumeEq)))

def conclusionReady (k : Nat) : Proof (n := 0) [] (.all (.all (.imp
    (.eq (.binary (check (k+1)) (.var 1) (.var 0)) .one)
    (ready k (.binary (proofCut k) (.var 1) (.var 0))
      (deniedCtx (rendered (.var 0)) (base k)) .zero)))) :=
  .allIntro (.allIntro (.impIntro (prepared (checkProofCut k assumeEq))))

end TowerReplay
end TimeTravelZF.Inaccessible.Theory.Compile
