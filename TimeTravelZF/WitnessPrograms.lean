import TimeTravelZF.WitnessAction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

variable {xs : Fin 2 → Term n} {p q u v : Program 2}

abbrev On (Δ : List (Formula n)) (xs : Fin 2 → Term n) (s : Program 2)
    (c j : Nat) (p q : Program 2) := Moves Δ s c j (.app p xs) (.app q xs)

def negP (h : On Δ xs s c j p q) : On Δ xs s c j (fixed 8 p) (fixed 8 q) :=
  change (fixedEq 8 (Proof.refl _)) (fixedEq 8 (Proof.refl _)) (neg h)

def exP (h : On Δ xs s (c+1) j p q) : On Δ xs s c j (fixed 10 p) (fixed 10 q) :=
  change (fixedEq 10 (Proof.refl _)) (fixedEq 10 (Proof.refl _)) (ex h)

def both (p q : Program 2) := fixed 9 (pairCode.apply₂ p q)
def implies (p q : Program 2) := fixed 8 (both p (fixed 8 q))
def equiv (p q : Program 2) := both (implies p q) (implies q p)

def bothP (l : On Δ xs s c j p q) (h : On Δ xs s c j u v) :
    On Δ xs s c j (both p u) (both q v) :=
  change (fixedEq 9 (binaryComp .pairCode p u xs (.refl _) (.refl _)))
    (fixedEq 9 (binaryComp .pairCode q v xs (.refl _) (.refl _))) (conj l h)

def impP (l : On Δ xs s c j p q) (h : On Δ xs s c j u v) :
    On Δ xs s c j (implies p u) (implies q v) :=
  negP (bothP l (negP h))

def iffP (l : On Δ xs s c j p q) (h : On Δ xs s c j u v) :
    On Δ xs s c j (equiv p u) (equiv q v) :=
  bothP (impP l h) (impP h l)

def Slot (Δ : List (Formula n)) (s : Program 2) (c j i l : Nat) :=
  Proof Δ (.eq (Fusion.action s c j (.numeral i)) (.numeral l))

variable {i l m t : Nat}

def slotAt (h : Slot Δ s c j i l) (lev : Proof Δ (.eq (depth k r) (.numeral c)))
    (dat : Proof Δ (.eq (.unary .rightCode k) (.numeral j))) :
    Proof Δ (.eq (act s k r (.numeral i)) (.numeral l)) :=
  (mapThree (underBinders s) (.refl _) lev dat).eqTrans h

def rawEq (xs : Fin 2 → Term n) (i m : Nat) :
    Proof Δ (.eq (.app (Source.Quote.form (.mem i m)) xs) (joinCode 1 (.numeral i) (.numeral m))) :=
  fixedEq 1 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs m))

def raw (xs : Fin 2 → Term n) (lft : Slot Δ s c j i l) (rt : Slot Δ s c j m t) :
    On Δ xs s c j (Source.Quote.form (.mem i m)) (Source.Quote.form (.mem l t)) := by
  refine change (rawEq xs i m) (rawEq xs l t) ?_
  intro r k _ lev dat
  exact (Target.atAtom s 1 (by decide) _ _ r k).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (slotAt lft lev dat) (slotAt rt lev dat)))

def member (xs : Fin 2 → Term n) (lft : Slot Δ s c j i l) (rt : Slot Δ s c j m t) :
    On Δ xs s c j (Source.Quote.form (belongsAt i m)) (Source.Quote.form (belongsAt l t)) := by
  refine change (Ax.quoteAtom xs 1 (by decide) i m) (Ax.quoteAtom xs 1 (by decide) l t) ?_
  intro r k room lev dat
  exact (Target.atRenderedAtom s 1 (by decide) _ _ r k room).eqTrans
    (mapOne (Source.render templates) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (slotAt lft lev dat) (slotAt rt lev dat))))

def raises (i : Nat) : Slot Δ liftIndex 0 0 i (i+1) := Fusion.liftBase _
def holds (c : Nat) : Slot Δ liftIndex (c+1) 0 0 0 := Rename.boundZero _ _ _

def raisesUnder (i : Nat) : Slot Δ liftIndex 1 0 (i+1) (i+2) :=
  (underSucc liftIndex (.numeral i) .zero .zero).eqTrans (mapOne .succ (raises i))

def popped (i : Nat) : Slot Δ instantiateIndex 0 0 (i+1) i :=
  (underZero instantiateIndex (.numeral (i+1)) .zero).eqTrans
    ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _)))

def popHead : Slot Δ instantiateIndex 0 0 0 0 :=
  (underZero instantiateIndex .zero .zero).eqTrans ((Inst.indexEq _ _).eqTrans (zeroBranch _ _))

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
