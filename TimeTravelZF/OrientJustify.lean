import TimeTravelZF.OrientRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

open TreeScan.Compare (same)
open Source.Clause (reverseEq equalAt search justify extend orient)

def related (g x y : Term n) :=
  Formula.imp (Formula.eq x y).neg (.imp (present g (same x y)).neg (present g (same y x)))

def add (a : Term n) (h : Proof Δ (related g x y)) : Proof Δ (related (push a g) x y) := by
  refine .impIntro (.impIntro (presentTail _ ?_))
  refine .impElim (.impElim (PRA.under _ (PRA.under _ h)) (.logical (.premise (.succ .zero)))) ?_
  exact .impIntro (.impElim (.logical (.premise (.succ .zero))) (presentTail _ assumeEq))

def swap (h : Proof Δ (related g x y)) : Proof Δ (related g y x) := by
  refine .impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro ?_)))
  refine .absurd (.impElim (.logical (.premise (.succ .zero))) ?_)
  refine .impElim (.impElim (PRA.under _ (PRA.under _ (PRA.under _ h))) ?_)
    (.logical (.premise .zero))
  exact .impIntro (.impElim (.logical (.premise (.succ (.succ (.succ .zero))))) (Proof.symmEq assumeEq))

def Reverse (q : Program 3) := ∀ {m : Nat} {Γ : List (Formula m)} {us : Fin 2 → Term m}
    {i j c : Program 2} {x y g : Term m},
    Proof Γ (.eq (.app i us) x) → Proof Γ (.eq (.app j us) y) → Proof Γ (.eq (.app c us) g) →
    Proof Γ (present g (same y x)) → Proof Γ (present g (tagTerm 8 (same x y))) →
    Proof Γ (rawAt q (.app (Source.Clause.reverseEq i j c) us) g)

variable {us : Fin 2 → Term n} {i j c z : Program 2}

def checked (paths : Diag.Paths q) (rev : Reverse q)
    (hi : Proof Δ (.eq (.app i us) x)) (hj : Proof Δ (.eq (.app j us) y))
    (hg : Proof Δ (.eq (.app c us) g)) (rel : Proof Δ (related g x y))
    (no : Proof Δ (present g (tagTerm 8 (same x y)))) :
    Proof Δ (rawAt q (.app (justify i j c) us) g) := by
  have eq := equality hi hj
  have scan := (binaryComp search _ _ us hg eq).eqTrans (searchEq g (same x y))
  unfold justify
  refine split (.eq x y) ?_ ?_
  · let P := Formula.eq x y
    have e : Proof (P :: Δ) P := assumeEq
    have target := mapTwo .nodeCode (Proof.refl (.numeral 8)) (mapOne (Source.render templates)
      (mapTwo .nodeCode (.refl (.numeral 0)) (mapTwo .pairCode (.refl x) e)))
    have ok := reflex paths (PRA.under P hi) (PRA.under P hg)
      (memTransport (.refl _) target (PRA.under P no))
    exact Close.rawMove (selectYes (equalYes ((PRA.under P hi).eqTrans e) (PRA.under P hj))
      (.refl (.app (Source.Clause.reflex i c) us))) (.refl _) ok
  · let P := (Formula.eq x y).neg
    have ne : Proof (P :: Δ) P := .logical (.premise .zero)
    let u := ifOne (search.apply₂ c (equalAt i j)) (clashP (equalAt i j) c) (Source.Clause.reverseEq i j c)
    refine Close.rawMove (selectNo (equalNo (PRA.under P hi) (PRA.under P hj) ne)
      (.refl (.app u us))) (.refl _) ?_
    let Q := present g (same x y)
    refine split Q ?_ ?_
    · have found : Proof (Q :: P :: Δ) Q := assumeEq
      have hit := (PRA.under Q (PRA.under P scan)).eqTrans found
      exact Close.rawMove (selectYes hit (.refl (.app (clashP (equalAt i j) c) us))) (.refl _)
        (clashAt paths.clashes (PRA.under _ (PRA.under _ eq)) (PRA.under _ (PRA.under _ hg))
          found (PRA.under _ (PRA.under _ no)))
    · have absent : Proof (Q.neg :: P :: Δ) Q.neg := .logical (.premise .zero)
      have back := Proof.impElim (PRA.under _ (Proof.impElim (PRA.under _ rel) ne)) absent
      have miss : Proof (Q.neg :: P :: Δ)
          (Formula.eq (.app (search.apply₂ c (equalAt i j)) us) .one).neg :=
        .impIntro (.impElim (PRA.under _ absent)
          ((PRA.under _ (PRA.under _ (PRA.under _ scan.symmEq))).eqTrans assumeEq))
      exact Close.rawMove (selectNo miss (.refl (.app (Source.Clause.reverseEq i j c) us))) (.refl _)
        (rev (PRA.under _ (PRA.under _ hi)) (PRA.under _ (PRA.under _ hj))
          (PRA.under _ (PRA.under _ hg)) back (PRA.under _ (PRA.under _ no)))

def orientAt (paths : Diag.Paths q) (rev : Reverse q)
    (hi : Proof Δ (.eq (.app i us) x)) (hj : Proof Δ (.eq (.app j us) y))
    (hg : Proof Δ (.eq (.app c us) g)) (rel : Proof Δ (related g x y))
    (prev : Proof Δ (rawAt q (.app z us) (push (same x y) g))) :
    Proof Δ (rawAt q (.app (orient i j c z) us) g) := by
  have eq := equality hi hj
  have grew := binaryComp .nodeCode _ _ us (fixedEq 8 eq) hg
  exact cutAt paths.cuts eq hg prev (checked paths rev hi hj grew (add _ rel) (presentHead _ _))

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
