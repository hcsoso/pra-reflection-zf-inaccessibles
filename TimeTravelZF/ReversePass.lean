import TimeTravelZF.ScriptVisit

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
open ZF.ScriptStack

variable (g : Program 2)

def beginPass (l : Term n) := Term.binary .pairCode l .zero

def passZero (v : Term n) : Proof Δ (.eq (.binary (pass g) .zero v) v) := by
  let xs : Fin 1 → Term n := Fin.cases v Fin.elim0
  exact (recBase v (.proj 0) ((consume g).apply₁ (.proj 1))).eqTrans (.equation (.proj 0 xs))

def passNext (k v : Term n) : Proof Δ (.eq (.binary (pass g) (.unary .succ k) v)
    (.unary (consume g) (.binary (pass g) k v))) := by
  let xs : Fin 3 → Term n := Fin.cases k (Fin.cases (.binary (pass g) k v) (Fin.cases v Fin.elim0))
  exact (recStep k v (.proj 0) ((consume g).apply₁ (.proj 1))).eqTrans
    (unaryComp _ (.proj 1) xs (.equation (.proj 1 xs)))

def consumeFrame (x l a : Term n) : Proof Δ (.eq
    (.unary (consume g) (.binary .pairCode (.binary .nodeCode x l) a))
    (.binary .pairCode l (.binary g x a))) := by
  let b := Term.binary .nodeCode x l
  let xs : Fin 1 → Term n := Fin.cases (.binary .pairCode b a) Fin.elim0
  have left : Proof Δ (.eq (.app .leftCode xs) b) := pairFields.left _ _
  have right : Proof Δ (.eq (.app .rightCode xs) a) := pairFields.right _ _
  have pos := left.eqTrans (nodeEq x l)
  have body := (unaryComp .pred _ xs pos).eqTrans (predSucc _)
  have hd := (unaryComp .leftCode _ xs body).eqTrans (pairFields.left _ _)
  have tl := (unaryComp .rightCode _ xs body).eqTrans (pairFields.right _ _)
  exact takeSucc _ (.proj 0) _ xs pos (binaryComp .pairCode _ _ xs tl
    (binaryComp g _ _ xs hd right))

def assembleEquation (l : Term n) : Proof Δ (.eq (.unary (assembleP g) l)
    (.unary .rightCode (.binary (pass g) (.unary Lists.size l) (beginPass l)))) := by
  let xs : Fin 1 → Term n := Fin.cases l Fin.elim0
  have init := binaryComp (Δ := Δ) .pairCode (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))
  exact unaryComp .rightCode _ xs (binaryComp (pass g) Lists.size _ xs (.refl _) init)

def compilerEquation (p : Term n) :
    Proof Δ (.eq (.unary (compiler g) p)
      (.unary .leftCode (.unary .pred (.unary (assembleP g)
        (savedLog rules p (firstState p .zero)))))) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact unaryComp .leftCode _ xs (unaryComp .pred _ xs
    (unaryComp (assembleP g) frameTrace xs (frameTraceEquation p)))

/-- The actual pass at the point where the unprocessed part should equal l.
The fuel counts consumed records, so idle forward steps cost nothing. -/
def rewind (total l : Term n) :=
  Term.binary (pass g) (.binary .sub (.unary Lists.size total) (.unary Lists.size l))
    (beginPass total)

def values (total l : Term n) := Term.unary .rightCode (rewind g total l)

def aligned (total l : Term n) :=
  Formula.conj (lower (.unary Lists.size total) (.unary Lists.size l))
    (.eq (rewind g total l) (.binary .pairCode l (values g total l)))

def rewindStart (total : Term n) :
    Proof Δ (.eq (rewind g total total) (beginPass total)) :=
  (mapTwo (pass g) (diffSelf _) (.refl _)).eqTrans (passZero _ _)

def valuesStart (total : Term n) : Proof Δ (.eq (values g total total) .zero) :=
  (mapOne .rightCode (rewindStart _ _)).eqTrans (pairFields.right _ _)

def alignedStart (total : Term n) : Proof Δ (aligned g total total) :=
  .conjIntro (withinSelf _) ((rewindStart g total).eqTrans
    (mapTwo .pairCode (.refl _) (valuesStart g total).symmEq))

def valuesEnd (total : Term n) :
    Proof Δ (.eq (values g total .zero) (.unary (assembleP g) total)) := by
  have d := (mapTwo (Δ := Δ) .sub (.refl (.unary Lists.size total)) sizeNil).eqTrans (subZero _)
  exact (mapOne .rightCode (mapTwo (pass g) d (.refl _))).eqTrans (assembleEquation _ _).symmEq

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
