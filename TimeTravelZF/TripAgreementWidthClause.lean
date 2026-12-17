import TimeTravelZF.TripAgreementWidthAtomic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement

namespace Clause
open Source.Clause (renderP specialize clashes useClause extend symmClosed congrClosed symmBody Rel)
open WidthScan.Compiler (rawValid moveRaw recodeForm)
open WidthScan.Compiler.Selection (OK Fit)
variable {x y a b d : Term n} {xs : Fin 2 → Term n} {p c u : Program 2}
variable {k m : Nat} {D : ZF.Formula}

def cellCtx (j : Nat) (op g l r : Program 2) (xs : Fin 2 → Term n) :
    Proof Δ (.eq (TreeScan.ctx (lowered (.app (cellP j op g l r) xs))) (.app g xs)) := by
  have e : xs = Fin.cases (xs 0) (Fin.cases (xs 1) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun z => Fin.elim0 z) k) i <;> rfl
  rw [e]
  exact (lowerContext _).eqTrans (Stock.cellContextEq j op g l r _ _)

def readContext (xs : Fin 2 → Term n) (k : Nat) (args : List (Program 2)) (p c : Program 2) :
    Proof Δ (.eq (TreeScan.ctx (lowered (.app (specialize k args p c) xs))) (.app c xs)) := by
  cases args with
  | cons i is => exact cellCtx 1 _ _ _ _ xs
  | nil =>
    cases k with
    | zero => exact cellCtx 0 _ _ _ _ xs
    | succ j => exact cellCtx 2 _ _ _ _ xs

def Ready (Δ : List (Formula n)) (xs : Fin 2 → Term n) (d : Term n)
    (k : Nat) (args : List (Program 2)) (a : Term n) :=
  ∀ {p c : Program 2}, Proof Δ (.eq (.app p xs) a) → Proof Δ (fitsAt d a) →
    OK Δ xs d (specialize k args p c)

def last : Ready Δ xs d 0 [] a := by
  intro p c _ _
  exact WidthScan.Compiler.Emit.clash (renderP p) c xs d

def more (tail : Ready Δ xs d k [] b) : Ready Δ xs d (k+1) [] (sourceJoin a b) := by
  intro p c hp sc
  have pair := (moreEq hp).eqTrans (tailEq _ _)
  have fst := (unaryComp .leftCode _ xs pair).eqTrans (pairFields.left a b)
  have snd := (unaryComp .rightCode _ xs pair).eqTrans (pairFields.right a b)
  let L := renderP (leftCode.apply₁ (bodyP p))
  let R := renderP (rightCode.apply₁ (bodyP p))
  have fit := joinScope sc
  have l : Fit Δ xs d L := recodeForm (unaryComp (Source.render templates) _ xs fst)
    (WidthScan.Compiler.render (.conjLeft fit))
  have r : Fit Δ xs d R := recodeForm (unaryComp (Source.render templates) _ xs snd)
    (WidthScan.Compiler.render (.conjRight fit))
  exact WidthScan.Compiler.Selection.branchAt c l r
    (WidthScan.Compiler.Emit.clash L (extend L c) xs d)
    (tail (c := extend R c) snd (.conjRight fit))

def supply {args : List (Program 2)} (D : ZF.Formula) (sc : D.Scoped (m+1)) (v : Rename.Slots n)
    (slot : Proof Δ (.eq (.app u xs) x)) (live : Slot Δ d x)
    (tail : Ready Δ xs d k args (Rename.shapeTerm 0 (ZF.push x v) D)) :
    Ready Δ xs d k (u :: args) (Rename.shapeTerm 0 v (.ex D)) := by
  intro p c hp fit
  let q := formulaInstantiate.apply₂ (bodyP p) u
  let g := extend (renderP q) c
  have body := (moreEq hp).eqTrans (tailEq _ _)
  have eq := Clauses.substitute (Δ := Δ) D sc v x
  have value := (binaryComp formulaInstantiate _ _ xs body slot).eqTrans eq
  have ok := fitMove eq (Inst.scope (existsScope fit) live)
  have actual := unaryComp (Source.render templates) _ xs value
  have ctx := (readContext (Δ := Δ) xs k args q g).eqTrans
    (binaryComp .nodeCode _ c xs (fixedEq 8 actual) (.refl _))
  exact WidthScan.Compiler.Emit.instanceAt (renderP (bodyP p)) c slot live ctx
    (WidthScan.Compiler.render ok) (tail (c := g) value ok)

end Clause

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
