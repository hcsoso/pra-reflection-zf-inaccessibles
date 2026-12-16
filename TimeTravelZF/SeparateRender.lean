import TimeTravelZF.WitnessReverse

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Program.Schema
variable {t w : Program 1}

def Renders (a : Term n) (xs : Fin 2 → Term n) (t : Program 1) (p : Program 2) :=
  Formula.eq (rendered (.unary t a)) (.app p xs)

def negative (e : Proof Δ (Renders a xs t p)) :
    Proof Δ (Renders a xs (Program.Schema.negP t) (fixed 8 p)) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  have src := fixedEq 2 (Proof.refl (Δ := Δ) (.app t ys))
  exact (mapOne (Source.render templates) src).eqTrans ((renderNeg _).eqTrans
    (fixedEq 8 e.symmEq).symmEq)

def existsP (e : Proof Δ (Renders a xs t p)) :
    Proof Δ (Renders a xs (Program.Schema.exP t) (fixed 10 p)) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  have src := fixedEq 4 (Proof.refl (Δ := Δ) (.app t ys))
  exact (mapOne (Source.render templates) src).eqTrans ((renderExists _).eqTrans
    (fixedEq 10 e.symmEq).symmEq)

def join (e : Proof Δ (Renders a xs t p)) (r : Proof Δ (Renders a xs w u)) :
    Proof Δ (Renders a xs (conjP t w) (both p u)) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  have src := fixedEq 3 (binaryComp (Δ := Δ) .pairCode t w ys (.refl _) (.refl _))
  exact (mapOne (Source.render templates) src).eqTrans ((renderJoin _ _).eqTrans
    (fixedEq 9 (binaryComp .pairCode p u xs e.symmEq r.symmEq)).symmEq)

def implication (e : Proof Δ (Renders a xs t p)) (r : Proof Δ (Renders a xs w u)) :
    Proof Δ (Renders a xs (Program.Schema.impP t w) (implies p u)) :=
  negative (join e (negative r))

def equivalence (e : Proof Δ (Renders a xs t p)) (r : Proof Δ (Renders a xs w u)) :
    Proof Δ (Renders a xs (Program.Schema.iffP t w) (Witness.equiv p u)) :=
  join (implication e r) (implication r e)

def membership (a : Term n) (xs : Fin 2 → Term n) (i j : Nat) :
    Proof Δ (Renders a xs (memP i j) (atom (belongsAt i j)).p) :=
  (mapOne (Source.render templates) (fixedEq 1 (binaryComp .pairCode _ _ (Fin.cases a Fin.elim0 : Fin 1 → Term n)
    (numeralEquation _ i) (numeralEquation _ j)))).eqTrans
    (Ax.quoteAtom xs 1 (by decide) i j).symmEq

def inside : Program 1 := allP (Program.Schema.iffP (memP 0 1)
  (conjP (memP 0 2) (matrix sepIndex)))

def interpreted (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Renders a xs inside comparisonP.all.p) :=
  negative (existsP (negative (equivalence (membership a xs 0 1)
    (join (membership a xs 0 2) (Fusion.separationMatrix sc e)))))

def outside (a : Term n) :
    Proof Δ (.eq (.unary Close.sep a) (existsCode (.unary inside a))) :=
  fixedEq 4 (Proof.refl (.unary inside a))

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
