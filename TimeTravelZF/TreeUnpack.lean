import TimeTravelZF.RenderJoin

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def unpackP : Program 2 := fixed 9 (.proj 0)
def bothP : Program 2 :=
  nodeCode.apply₂ (leftCode.apply₁ (.proj 0)) (nodeCode.apply₂ (rightCode.apply₁ (.proj 0)) (.proj 1))
def unpackRule := unaryRule 3 unpackP bothP

def unpackEq (v g : Term n) : Proof Δ (.eq (.binary unpackP v g) (tagTerm 9 v)) := by
  let xs : Fin 2 → Term n := Fin.cases v (Fin.cases g Fin.elim0)
  exact fixedEq 9 (xs := xs) (p := .proj 0) (.equation (.proj 0 xs))

def bothEq (v g : Term n) :
    Proof Δ (.eq (.binary bothP v g) (push (.unary .leftCode v) (push (.unary .rightCode v) g))) := by
  let xs : Fin 2 → Term n := Fin.cases v (Fin.cases g Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) xs) v) := .equation (.proj 0 xs)
  exact binaryComp .nodeCode _ _ xs (unaryComp .leftCode _ xs h)
    (binaryComp .nodeCode _ (.proj 1) xs (unaryComp .rightCode _ xs h) (.equation (.proj 1 xs)))

def unpackIntro {q : Program 3} (path : Includes unpackRule q) {a b g l : Term n}
    (mem : Proof Δ (present g (targetJoin a b))) (ok : Proof Δ (provesAt q l (push a (push b g)))) :
    Proof Δ (provesAt q (unaryCell 3 (.binary .pairCode a b) g l) g) :=
  unaryIntro path (unpackEq _ _) ((bothEq _ _).eqTrans (mapTwo .nodeCode (pairFields.left a b)
    (mapTwo .nodeCode (pairFields.right a b) (.refl _)))) mem ok

def unpackElim {q : Program 3} {x g : Term n} (h : Proof Δ (enabled unpackRule q x g)) :
    let v := argument x
    Proof Δ (.conj (.eq x (unaryCell 3 v g (lhs x)))
      (.conj (present g (tagTerm 9 v))
        (provesAt q (lhs x) (push (.unary .leftCode v) (push (.unary .rightCode v) g))))) :=
  unaryElim h (unpackEq _ _) (bothEq _ _)

def translatePair (a b g : Term n) :
    Proof Δ (.eq (translated (push a (push b g))) (push (rendered a) (push (rendered b) (translated g)))) :=
  (imageCons (Source.render ZF.Bisimulation.templates) a _).eqTrans
    (mapTwo .nodeCode (.refl _) (imageCons _ b g))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
