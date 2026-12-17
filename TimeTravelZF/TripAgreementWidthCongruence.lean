import TimeTravelZF.TripAgreementWidthClause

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

def use {args : List (Program 2)} (book : Source.Closed (Source.Clause.image D))
    (sc : D.Scoped 0) (closed : F.Fits 0 0 (Source.Clause.image D))
    (ready : Ready Δ xs d k args (Rename.shapeTerm 0 Term.numeral D)) :
    OK Δ xs d (useClause D book k args c) := by
  have fit := Clauses.scope (v := Term.numeral) (Δ := Δ) (d := d) D sc
    (fun i hi => False.elim (by omega))
  let src := fixedZF 2 D
  have eq := Clauses.fixedSyntax (Δ := Δ) xs D
  have top : Fit Δ xs d (renderP src) := recodeForm
    (unaryComp (Source.render templates) _ xs eq) (WidthScan.Compiler.render fit)
  exact WidthScan.Compiler.Emit.cutAt c top
    (WidthScan.Compiler.weaken (Clauses.address book xs) (nodeCode.apply₂ (renderP src) c)
      (WidthScan.Compiler.closedBook book closed d))
    (ready (c := extend (renderP src) c) eq fit)

def reverse {i j : Program 2} (hi : Proof Δ (.eq (.app i xs) x))
    (hj : Proof Δ (.eq (.app j xs) y)) (hx : Slot Δ d x) (hy : Slot Δ d y) :
    OK Δ xs d (Source.Clause.reverseEq i j c) := by
  let A := symmBody 0 1
  exact use (args := [i,j]) (k := 1) symmClosed Source.Clause.symm_scope (by decide)
    (supply (m := 0) A.ex (by decide) Term.numeral hi hx
      (supply (m := 1) A (by decide) (ZF.push x Term.numeral) hj hy (more last)))

def direct {i j l r : Program 2} (rel : Rel)
    (hi : Proof Δ (.eq (.app i xs) a)) (hj : Proof Δ (.eq (.app j xs) b))
    (hl : Proof Δ (.eq (.app l xs) x)) (hr : Proof Δ (.eq (.app r xs) y))
    (ha : Slot Δ d a) (hb : Slot Δ d b) (hx : Slot Δ d x) (hy : Slot Δ d y) :
    OK Δ xs d (Source.Clause.directed rel i j l r c) := by
  let A := Source.Clause.body rel 0 1 2 3
  let one := ZF.push y Term.numeral
  let two := ZF.push x one
  let three := ZF.push b two
  have sc : A.Scoped 4 := by cases rel <;> decide
  have sc1 := (ZF.Formula.scoped_ex 3 A).mpr sc
  have sc2 := (ZF.Formula.scoped_ex 2 A.ex).mpr sc1
  have sc3 := (ZF.Formula.scoped_ex 1 A.ex.ex).mpr sc2
  refine use (args := [r,l,j,i]) (k := 3) (congrClosed rel) (Source.Clause.congr_scope rel)
    (by cases rel <;> decide)
    (supply A.ex.ex.ex sc3 Term.numeral hr hy (supply A.ex.ex sc2 one hl hx
      (supply A.ex sc1 two hj hb (supply A sc three hi ha ?_))))
  cases rel <;> exact more (more (more last))

end Clause

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
