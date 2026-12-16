import TimeTravelZF.TemplateSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename

/-- The templates use only atoms, negation, conjunction and object
quantification. Offsets zero and six describe the two tag conventions. -/
structure Action (s : Program 2) (off : Nat) where
  run : Program 2
  atom : ∀ {n : Nat} {Γ : List (Formula n)} (j : Nat), j < 2 → ∀ x y r k : Term n,
    Proof Γ (.eq (.binary run (key (joinCode j x y) r) k)
      (joinCode j (act s k r x) (act s k r y)))
  unary : ∀ {n : Nat} {Γ : List (Formula n)} (a r k : Term n),
    Proof Γ (Internal.lower r (tagTerm (2+off) a)) →
    Proof Γ (.eq (.binary run (key (tagTerm (2+off) a) r) k)
      (tagTerm (2+off) (.binary run (key a r) k)))
  both : ∀ {n : Nat} {Γ : List (Formula n)} (a b r k : Term n),
    Proof Γ (Internal.lower r (joinCode (3+off) a b)) →
    Proof Γ (.eq (.binary run (key (joinCode (3+off) a b) r) k)
      (joinCode (3+off) (.binary run (key a r) k) (.binary run (key b r) k)))
  bind : ∀ {n : Nat} {Γ : List (Formula n)} (a r k : Term n),
    Proof Γ (Internal.lower r (tagTerm (4+off) a)) →
    Proof Γ (.eq (.binary run (key (tagTerm (4+off) a) r) k)
      (tagTerm (4+off) (.binary run (key a (.unary .pred r)) k)))

def pureAction (s : Program 2) : Action s 0 where
  run := paramCourse (Renaming.step s)
  atom := atAtom s
  unary := atNeg s
  both := atJoin s
  bind := atExists s

namespace Action
variable {s : Program 2} {off : Nat} (f : Action s off)

def onTemplate (a : ZF.Formula) {m : Nat} {u v : Slots n} {r k : Term n}
    (sc : a.Scoped m) (room : Room Δ (shapeTerm off u a) r k) (h : Matches Δ s r k m u v) :
    Proof Δ (.eq (.binary f.run (key (shapeTerm off u a) r) k) (shapeTerm off v a)) := by
  match a with
  | .eq i j =>
    have w := (ZF.Formula.scoped_eq _ _ _).mp sc
    exact (f.atom 0 (by decide) (u i) (u j) r k).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h i w.1) (h j w.2)))
  | .mem i j =>
    have w := (ZF.Formula.scoped_mem _ _ _).mp sc
    exact (f.atom 1 (by decide) (u i) (u j) r k).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h i w.1) (h j w.2)))
  | .neg a =>
    have sub := bodySmaller (Δ := Δ) (.numeral (2+off)) (shapeTerm off u a)
    exact (f.unary _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
      (onTemplate a ((ZF.Formula.scoped_neg _ _).mp sc) (room.below sub) h))
  | .conj a b =>
    have w := (ZF.Formula.scoped_conj _ _ _).mp sc
    have l := leftSmaller (Δ := Δ) (.numeral (3+off)) (shapeTerm off u a) (shapeTerm off u b)
    have t := rightSmaller (Δ := Δ) (.numeral (3+off)) (shapeTerm off u a) (shapeTerm off u b)
    exact (f.both _ _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (onTemplate a w.1 (room.below l) h) (onTemplate b w.2 (room.below t) h)))
  | .ex a =>
    have sub := bodySmaller (Δ := Δ) (.numeral (4+off)) (shapeTerm off (extend u) a)
    exact (f.bind _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
      (onTemplate a ((ZF.Formula.scoped_ex _ _).mp sc) (room.bind sub) (h.more (room.deeper sub))))
termination_by structural a

end Action

def substituteTemplate (a : ZF.Formula) (sc : a.Scoped 2) (x y : Term n) :
    Proof Δ (.eq (.unary (Source.atomP a) (key x y)) (shapeTerm 0 (twoSlots x y) a)) := by
  let xs : Fin 1 → Term n := Fin.cases (key x y) Fin.elim0
  let t := shapeTerm 0 (Term.numeral : Slots n) a
  have p : Proof Δ (.eq (.app (.proj 0) xs) (key x y)) := .equation (.proj 0 xs)
  exact (binaryComp (formulaRename Source.substitutePair) _ _ xs (fixedSyntax xs a) p).eqTrans
    ((launch Source.substitutePair t (key x y)).eqTrans
      ((pureAction Source.substitutePair).onTemplate a sc (initial t (key x y)) (pairMatches t x y)))

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
