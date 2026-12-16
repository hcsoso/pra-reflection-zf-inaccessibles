import TimeTravelZF.OrientJustify

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

open TreeScan.Compare (same triple)
open Source.Clause (Rel directed atomProgram)

def tag : Rel → Nat
  | .eq => 0
  | .mem => 1

def Direct (q : Program 3) := ∀ {m : Nat} {Γ : List (Formula m)} {us : Fin 2 → Term m}
    {i j k l c : Program 2} {a b x y g : Term m} (s : Rel),
    Proof Γ (.eq (.app i us) a) → Proof Γ (.eq (.app j us) b) →
    Proof Γ (.eq (.app k us) x) → Proof Γ (.eq (.app l us) y) → Proof Γ (.eq (.app c us) g) →
    Proof Γ (present g (same x a)) → Proof Γ (present g (same b y)) →
    Proof Γ (present g (rendered (joinCode (tag s) a b))) →
    Proof Γ (present g (tagTerm 8 (rendered (joinCode (tag s) x y)))) →
    Proof Γ (rawAt q (.app (directed s i j k l c) us) g)

structure Rules (q : Program 3) where
  paths : Diag.Paths q
  rev : Reverse q
  direct : Direct q

def derive (h : Rules q) (s : Rel) {us : Fin 2 → Term n} {i j k t c : Program 2}
    (hi : Proof Δ (.eq (.app i us) a)) (hj : Proof Δ (.eq (.app j us) b))
    (hk : Proof Δ (.eq (.app k us) x)) (ht : Proof Δ (.eq (.app t us) y))
    (hg : Proof Δ (.eq (.app c us) g))
    (left : Proof Δ (related g a x)) (right : Proof Δ (related g b y))
    (pos : Proof Δ (present g (rendered (joinCode (tag s) a b))))
    (neg : Proof Δ (present g (tagTerm 8 (rendered (joinCode (tag s) x y))))) :
    Proof Δ (rawAt q (.app (Source.Clause.atomic s i j k t c) us) g) := by
  have first := binaryComp .nodeCode _ _ us (equality hk hi) hg
  have second := binaryComp .nodeCode _ _ us (equality hj ht) first
  exact orientAt h.paths h.rev hk hi hg (swap left)
    (orientAt h.paths h.rev hj ht first (add _ right)
      (h.direct s hi hj hk ht second (presentTail _ (presentHead _ _)) (presentHead _ _)
        (presentTail _ (presentTail _ pos)) (presentTail _ (presentTail _ neg))))

def atomAt (h : Rules q) (s : Rel) {i j : Term n}
    (left : Proof Δ (related (triple i j (joinCode (tag s) a b) (joinCode (tag s) x y)) a x))
    (right : Proof Δ (related (triple i j (joinCode (tag s) a b) (joinCode (tag s) x y)) b y)) :
    Proof Δ (rawAt q (.binary (Source.Matrix.atomicCase (atomProgram s))
      (Compare.state i j (joinCode (tag s) a b) (joinCode (tag s) x y)) .zero)
      (triple i j (joinCode (tag s) a b) (joinCode (tag s) x y))) := by
  let ctx := triple i j (joinCode (tag s) a b) (joinCode (tag s) x y)
  let ab := Term.binary .pairCode a b
  let xy := Term.binary .pairCode x y
  let z := Term.binary .pairCode ab xy
  let us : Fin 2 → Term n := Fin.cases z (Fin.cases ctx Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) us) z) := .equation (.proj 0 us)
  have u := (unaryComp .leftCode _ us p).eqTrans (pairFields.left ab xy)
  have v := (unaryComp .rightCode _ us p).eqTrans (pairFields.right ab xy)
  exact Close.rawMove (Compare.atomic i j ab xy .zero (atomProgram s) (tag s)) (.refl _)
    (derive h s ((unaryComp .leftCode _ us u).eqTrans (pairFields.left _ _))
      ((unaryComp .rightCode _ us u).eqTrans (pairFields.right _ _))
      ((unaryComp .leftCode _ us v).eqTrans (pairFields.left _ _))
      ((unaryComp .rightCode _ us v).eqTrans (pairFields.right _ _))
      (c := .proj 1) (.equation (.proj 1 us)) left right
      (presentTail _ (presentHead _ _)) (presentTail _ (presentTail _ (presentHead _ _))))

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
