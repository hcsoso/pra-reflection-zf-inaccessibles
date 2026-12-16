import TimeTravelZF.QuoteProof

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Stock
open Source.Quote

def opAt (e : Entry) (x y : Term n) := Term.binary (op e.tree) x y
def ctxAt (e : Entry) (x y : Term n) := Term.binary (contextP e.ctx) x y

def quotedHit (e : Entry) (h : e.valid) (x y : Term n) :
    Proof Δ (hit e (opAt e x y) (ctxAt e x y)) := by
  let xs : Fin 2 → Term n := Fin.cases (opAt e x y) (Fin.cases (ctxAt e x y) Fin.elim0)
  exact (binaryComp .pairCode (op e.tree) (contextP e.ctx) xs
    (opClosed (a := opAt e x y) (b := ctxAt e x y) (c := x) (d := y) e.tree h.1)
    (contextClosed e.ctx)).symmEq

def quotedLookup (es : List Entry) (valid : Valid es) (e : Entry) (i : Nat)
    (atIndex : es[i]? = some e) (x y : Term n) :
    Proof Δ (testAt es (opAt e x y) (ctxAt e x y)) :=
  introduce i atIndex (quotedHit e (valid e (List.mem_of_getElem? atIndex)) x y)

/-- Read the operation and context stored in a leaf address. -/
def query (es : List Entry) : Program 1 :=
  let fields := rightCode.apply₁ tailP
  (lookup es).apply₂ (leftCode.apply₁ fields) (rightCode.apply₁ fields)

def cellTerm (s u g l r : Term n) :=
  Term.binary .nodeCode (.binary .pairCode s (.binary .pairCode u g)) (.binary .pairCode l r)

def queryEq (es : List Entry) (s u g l r : Term n) :
    Proof Δ (.eq (.unary (query es) (cellTerm s u g l r)) (.binary (lookup es) u g)) := by
  let xs : Fin 1 → Term n := Fin.cases (cellTerm s u g l r) Fin.elim0
  have outer : Proof Δ (.eq (.app tailP xs) (.binary .pairCode s (.binary .pairCode u g))) :=
    pairFields.tailNode _ _
  have inner := (unaryComp .rightCode _ xs outer).eqTrans (pairFields.right _ _)
  exact binaryComp (lookup es) _ _ xs
    ((unaryComp .leftCode _ xs inner).eqTrans (pairFields.left _ _))
    ((unaryComp .rightCode _ xs inner).eqTrans (pairFields.right _ _))

def leafEq (t : Tree) (h : arithmetic t = true) (g : Ctx) (x y : Term n) :
    Proof Δ (.eq (.binary (addr t g) x y)
      (cellTerm .zero (.binary (op t) x y) (.binary (contextP g) x y) .zero .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have inner := binaryComp (Δ := Δ) .pairCode (op t) (contextP g) xs (.refl _) (.refl _)
  have cell := binaryComp .nodeCode _ _ xs (binaryComp .pairCode _ _ xs z inner)
    (binaryComp .pairCode _ _ xs z z)
  cases t <;> try contradiction
  all_goals exact cell

def cellLookup (es : List Entry) (valid : Valid es) (e : Entry) (i : Nat)
    (atIndex : es[i]? = some e) (x y : Term n) :
    Proof Δ (.eq (.unary (query es) (.binary (addr e.tree e.ctx) x y)) .one) := by
  have ht := (valid e (List.mem_of_getElem? atIndex)).1
  exact (mapOne (query es) (leafEq e.tree ht e.ctx x y)).eqTrans
    ((queryEq _ _ _ _ _ _).eqTrans (quotedLookup es valid e i atIndex x y))

theorem coveredDeductions {t : Tree} {g : Ctx} (cov : SupportedTree t g)
    (e : Entry) (mem : e ∈ collect (Replay.lower t g) g) (x y : Term n) :
    Nonempty (Proof Δ (.eq (.unary (query sourceStock) (.binary (addr e.tree e.ctx) x y)) .one)) := by
  have inside := cov e ((lowerMem e t g).mp mem)
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp inside
  exact ⟨cellLookup sourceStock sourceValid e i h x y⟩

end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
