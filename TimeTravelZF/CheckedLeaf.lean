import TimeTravelZF.LeafLookup

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace Stock
open Source.Quote

def keyOf (x : Term n) := Term.unary .rightCode (.unary tailP x)
def shell (k : Term n) := Term.binary .nodeCode (.binary .pairCode .zero k)
  (.binary .pairCode .zero .zero)

def leafP : Program 1 :=
  nodeCode.apply₂ (pairCode.apply₂ (.zero 1) (rightCode.apply₁ tailP))
    (pairCode.apply₂ (.zero 1) (.zero 1))

def checkedLeaf (es : List Entry) : Program 1 := gate (.proj 0) leafP (query es)

def shellEq (x : Term n) :
    Proof Δ (.eq (.unary leafP x) (shell (keyOf x))) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  exact binaryComp .nodeCode _ _ xs
    (binaryComp .pairCode _ _ xs z (unaryComp .rightCode tailP xs (.refl _)))
    (binaryComp .pairCode _ _ xs z z)

def shellMap {k l : Term n} (h : Proof Δ (.eq k l)) :
    Proof Δ (.eq (shell k) (shell l)) :=
  mapTwo .nodeCode (mapTwo .pairCode (.refl _) h) (.refl _)

def openQuery (es : List Entry) (x : Term n) :
    Proof Δ (.eq (.unary (query es) x) (.binary (lookup es)
      (.unary .leftCode (keyOf x)) (.unary .rightCode (keyOf x)))) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have h := unaryComp (Δ := Δ) .rightCode tailP xs (.refl _)
  exact binaryComp (lookup es) _ _ xs (unaryComp .leftCode _ xs h) (unaryComp .rightCode _ xs h)

def cellKeyEq (s u g l r : Term n) :
    Proof Δ (.eq (keyOf (cellTerm s u g l r)) (.binary .pairCode u g)) :=
  (mapOne .rightCode (pairFields.tailNode _ _)).eqTrans (pairFields.right _ _)

def checkedIntro (es : List Entry) (valid : Valid es) (e : Entry) (i : Nat)
    (pos : es[i]? = some e) (a b : Term n) :
    Proof Δ (.eq (.unary (checkedLeaf es) (.binary (addr e.tree e.ctx) a b)) .one) := by
  let x := Term.binary (addr e.tree e.ctx) a b
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have h := leafEq (Δ := Δ) e.tree (valid e (List.mem_of_getElem? pos)).1 e.ctx a b
  have k := (mapOne .rightCode (mapOne tailP h)).eqTrans (cellKeyEq _ _ _ _ _)
  exact gateIntro (a := .proj 0) (b := leafP) (c := query es) (xs := xs)
    (.equation (.proj 0 xs)) (shellEq x) (h.eqTrans (shellMap k.symmEq))
    (cellLookup es valid e i pos a b)

/-- An accepted address is exactly one of the quoted leaves, including
the node tag and both empty child fields. -/
def checkedElim {R : Formula n} {es : List Entry} (valid : Valid es) (x : Term n)
    (h : Proof Δ (.eq (.unary (checkedLeaf es) x) .one))
    (branch : ∀ e ∈ es, e.valid →
      Proof Δ (.imp (.eq x (.binary (addr e.tree e.ctx) .zero .zero)) R)) :
    Proof Δ R := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have split := gateElim (a := .proj 0) (b := leafP) (c := query es) (xs := xs)
    (.equation (.proj 0 xs)) (shellEq x) h
  let u := Term.unary .leftCode (keyOf x)
  let g := Term.unary .rightCode (keyOf x)
  refine restoreAt valid u g ((openQuery es x).symmEq.eqTrans (.conjRight split)) ?_
  intro e mem ok
  let P := Formula.conj (.eq u (opAt e u g)) (.eq g (ctxAt e u g))
  have parts : Proof (P :: Δ) P := .logical (.premise .zero)
  have k := (PairRange.allPairs (keyOf x)).symmEq.eqTrans (mapTwo .pairCode
    ((Proof.conjLeft parts).eqTrans (opClosed (c := .zero) (d := .zero) e.tree ok.1))
    ((Proof.conjRight parts).eqTrans (contextClosed (c := .zero) (d := .zero) e.ctx)))
  exact .impIntro (.impElim (PRA.under P (branch e mem ok))
    ((PRA.under P (Proof.conjLeft split)).eqTrans ((shellMap k).eqTrans
      (leafEq e.tree ok.1 e.ctx .zero .zero).symmEq)))

end Stock
end TimeTravelZF.Aux.Replay.Numeric.Internal
