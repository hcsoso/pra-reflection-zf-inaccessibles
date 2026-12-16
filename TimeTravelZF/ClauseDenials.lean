import TimeTravelZF.ClauseSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Clauses
open Script.Scan Lowering Single ZF.Bisimulation
open Rename (shapeTerm)
open Source.Clause (renderP specialize clashes useClause)

variable {q : Program 3} {x y a b g d l r : Term n}
variable {xs : Fin 2 → Term n} {p c u : Program 2} {k m : Nat} {v : Rename.Slots n} {D : ZF.Formula}

def Retains (Δ : List (Formula n)) (g r : Term n) :=
  ∀ {b : Term n}, Proof Δ (present g b) → Proof Δ (present r b)

def Retains.grow (h : Retains Δ g r) (a : Term n) : Retains Δ g (push a r) :=
  fun mem => presentTail a (h mem)

def EndCase (Δ : List (Formula n)) (xs : Fin 2 → Term n) (q : Program 3)
    (g : Term n) (k : Nat) (a : Term n) :=
  ∀ {p c : Program 2} {r : Term n}, Proof Δ (.eq (.app p xs) a) →
    Proof Δ (.eq (.app c xs) r) → Retains Δ g r → Proof Δ (present r (tagTerm 8 (rendered a))) →
    Proof Δ (rawAt q (.app (clashes k p c) xs) r)

def last (paths : Compare.Paths q) (pos : Proof Δ (present g (rendered a))) :
    EndCase Δ xs q g 0 a := by
  intro p c r hp hc keep no
  exact Orient.clashAt paths.clashes (unaryComp (Source.render templates) _ xs hp) hc (keep pos) no

def lastNeg (paths : Compare.Paths q) (neg : Proof Δ (present g (tagTerm 8 (rendered a)))) :
    EndCase Δ xs q g 0 (negCode a) :=
  last paths (memTransport (.refl _) (renderNeg _) neg)

def more (paths : Compare.Paths q) (pos : Proof Δ (present g (rendered a)))
    (tail : EndCase Δ xs q g k b) : EndCase Δ xs q g (k+1) (sourceJoin a b) := by
  intro p c r hp hc keep no
  have pair := (moreEq hp).eqTrans (tailEq _ _)
  have fst := (unaryComp .leftCode _ xs pair).eqTrans (pairFields.left a b)
  have snd := (unaryComp .rightCode _ xs pair).eqTrans (pairFields.right a b)
  have l := unaryComp (Source.render templates) _ xs fst
  have u := unaryComp (Source.render templates) _ xs snd
  have denied := memTransport (.refl _) (mapTwo .nodeCode (.refl _) (renderJoin a b).symmEq) no
  exact Compare.branch paths l u hc denied
    (Orient.clashAt paths.clashes l (binaryComp .nodeCode _ _ xs (fixedEq 8 l) hc)
      (presentTail _ (keep pos)) (presentHead _ _))
    (tail snd (binaryComp .nodeCode _ _ xs (fixedEq 8 u) hc) (keep.grow _) (presentHead _ _))

def Ready (Δ : List (Formula n)) (xs : Fin 2 → Term n) (q : Program 3)
    (g : Term n) (k : Nat) (args : List (Program 2)) (a : Term n) :=
  ∀ {p c : Program 2} {r : Term n}, Proof Δ (.eq (.app p xs) a) →
    Proof Δ (.eq (.app c xs) r) → Retains Δ g r → Proof Δ (present r (tagTerm 8 (rendered a))) →
    Proof Δ (rawAt q (.app (specialize k args p c) xs) r)

def done (endCase : EndCase Δ xs q g k a) : Ready Δ xs q g k [] a :=
  fun hp hc keep no => endCase hp hc keep no

def openOne {args : List (Program 2)} (paths : Compare.BinderPaths q)
    (slot : Proof Δ (.eq (.app u xs) x)) (sc : Proof Δ (fitsAt d a))
    (eq : Proof Δ (.eq (Compare.inst a x) b)) (tail : Ready Δ xs q g k args b) :
    Ready Δ xs q g k (u :: args) (existsCode a) := by
  intro p c r hp hc keep no
  have body := (moreEq hp).eqTrans (tailEq _ _)
  have value := (binaryComp formulaInstantiate _ _ xs body slot).eqTrans eq
  have actual := unaryComp (Source.render templates) _ xs value
  have bigger := binaryComp .nodeCode _ _ xs (fixedEq 8 actual) hc
  have sub := tail value bigger (keep.grow _) (presentHead _ _)
  have e := (Commute.renameFormula instantiateIndex x sc).symmEq.eqTrans
    (mapOne (Source.render templates) eq)
  have mem := memTransport (.refl _) (mapTwo .nodeCode (.refl _) (renderExists a).symmEq) no
  exact Compare.openRule paths (unaryComp (Source.render templates) _ xs body) slot hc mem
    (transport (.refl _) (mapTwo .nodeCode (mapTwo .nodeCode (.refl _) e) (.refl r)) sub)

def supply {args : List (Program 2)} (paths : Compare.BinderPaths q)
    (D : ZF.Formula) (sc : D.Scoped (m+1)) (v : Rename.Slots n)
    (slot : Proof Δ (.eq (.app u xs) x))
    (tail : Ready Δ xs q g k args (shapeTerm 0 (ZF.push x v) D)) :
    Ready Δ xs q g k (u :: args) (shapeTerm 0 v (.ex D)) :=
  openOne paths slot (scope D sc (covers (Rename.extend v) _)) (substitute D sc v x) tail

end TreeScan.Clauses
end TimeTravelZF.Aux.Replay.Numeric.Internal
