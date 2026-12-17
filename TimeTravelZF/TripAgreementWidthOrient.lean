import TimeTravelZF.TripAgreementWidthCongruence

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

open Source.Clause (equalAt pushEq)
variable {i j : Program 2}

def reflex (hi : Proof Δ (.eq (.app i xs) x)) (hx : Slot Δ d x) :
    OK Δ xs d (Source.Clause.reflex i c) := by
  have e := Diag.build hi (Diag.quoteBody xs) (Orient.equality hi hi) (Proof.refl (.app c xs))
    (Clauses.address Source.diagonalLeaf xs) (ClosedUse.rawCtx _)
  have fit := Clauses.atomScope 0 (by decide) hx hx
  exact WidthScan.change ((mapOne lowerCode e).eqTrans (Diag.lowerTree _ _ _)).symmEq (.refl _)
    (WidthScan.cut (WidthScan.Compiler.diagonal d)
      (WidthScan.keep (WidthScan.Compiler.library 0 (by decide) (fitOfGap (zeroAdd d))))
      (WidthScan.cut (ObjectWalk.DiagonalRead.deny (WidthScan.Compiler.render fit))
        (WidthScan.instanceAt (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq) hx))
        (WidthScan.terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide)
          (by decide) (by decide))))

def choose (p : Program 2) (left : OK Δ xs d i) (right : OK Δ xs d j) :
    OK Δ xs d (ifOne p i j) := by
  let P := Formula.eq (.app p xs) .one
  refine Orient.split P ?_ ?_
  · have hit : Proof (P :: Δ) P := assumeEq
    exact moveRaw (Orient.selectYes hit (Proof.refl (.app i xs))).symmEq (.refl _) (PRA.under P left)
  · have miss : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    exact moveRaw (Orient.selectNo miss (Proof.refl (.app j xs))).symmEq (.refl _) (PRA.under P.neg right)

def orient (hi : Proof Δ (.eq (.app i xs) x)) (hj : Proof Δ (.eq (.app j xs) y))
    (hx : Slot Δ d x) (hy : Slot Δ d y) (prev : OK Δ xs d p) :
    OK Δ xs d (Source.Clause.orient i j c p) := by
  let g := extend (equalAt i j) c
  have eq : Fit Δ xs d (equalAt i j) := recodeForm (Orient.equality hi hj)
    (WidthScan.Compiler.render (Clauses.atomScope 0 (by decide) hx hy))
  exact WidthScan.Compiler.Emit.cutAt c eq prev
    (choose _ (reflex (c := g) hi hx)
      (choose _ (WidthScan.Compiler.Emit.clash (equalAt i j) g xs d)
        (reverse (c := g) hi hj hx hy)))

def atomic : Atomic := by
  intro m Γ a b x y w g rel ha hb hx hy
  let ab := Term.binary .pairCode a b
  let xy := Term.binary .pairCode x y
  let z := Term.binary .pairCode ab xy
  let us : Fin 2 → Term m := Fin.cases z (Fin.cases g Fin.elim0)
  have p : Proof Γ (.eq (.app (.proj 0) us) z) := .equation (.proj 0 us)
  have u := (unaryComp .leftCode _ us p).eqTrans (pairFields.left ab xy)
  have v := (unaryComp .rightCode _ us p).eqTrans (pairFields.right ab xy)
  have A := (unaryComp .leftCode _ us u).eqTrans (pairFields.left a b)
  have B := (unaryComp .rightCode _ us u).eqTrans (pairFields.right a b)
  have X := (unaryComp .leftCode _ us v).eqTrans (pairFields.left x y)
  have Y := (unaryComp .rightCode _ us v).eqTrans (pairFields.right x y)
  let g₁ := Source.Clause.pushEq (leftCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2)))
    (leftCode.apply₁ (leftCode.apply₁ (.proj 0))) (.proj 1)
  let g₂ := Source.Clause.pushEq (rightCode.apply₁ (leftCode.apply₁ (.proj 0 : Program 2)))
    (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) g₁
  exact orient (c := .proj 1) X A hx ha (orient (c := g₁) B Y hb hy
    (direct (c := g₂) rel A B X Y ha hb hx hy))

def substitution : WidthScan.Compiler.Matrix := instances (aligned atomic)

def separation : WidthScan.Compiler.Base 7 Source.Family.separationBase :=
  WidthScan.Compiler.Selection.base (mapped (aligned atomic))

def remaining (rep : WidthScan.Compiler.Base 8 Source.replacementBase) : WidthScan.Compiler.Bases :=
  ⟨substitution, separation, rep⟩

end Clause

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
