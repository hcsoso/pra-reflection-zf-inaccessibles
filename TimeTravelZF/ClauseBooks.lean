import TimeTravelZF.ClauseDenials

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

open Source.Clause (image)
open Source (Closed)

def fixedSyntax (xs : Fin 2 → Term n) : (A : ZF.Formula) →
    Proof Δ (.eq (.app (fixedZF 2 A) xs) (shapeTerm 0 Term.numeral A))
  | .eq i j => fixedEq 0 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j))
  | .mem i j => fixedEq 1 (binaryComp .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j))
  | .neg A => fixedEq 2 (fixedSyntax xs A)
  | .conj A B => fixedEq 3 (binaryComp .pairCode _ _ xs (fixedSyntax xs A) (fixedSyntax xs B))
  | .ex A => by
    rw [shapeTerm,Rename.extendNumerals]
    exact fixedEq 4 (fixedSyntax xs A)

def address {A : F} (book : Closed A) (xs : Fin 2 → Term n) :
    Proof Δ (.eq (.app (Source.Quote.addr book.proof [A]) xs) (ClosedUse.raw book)) := by
  have e : xs = Fin.cases (xs 0) (Fin.cases (xs 1) Fin.elim0) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun z => Fin.elim0 z) k) j <;> rfl
  rw [e]
  exact Stock.addressClosed _ _

def useBook (book : Closed (image D)) (path : Includes (ClosedUse.rule book) q)
    (hg : Proof Δ (.eq (.app c xs) g)) (mem : Proof Δ (present g (rendered (Ax.syntaxTerm D)))) :
    Proof Δ (rawAt q (.app (Source.weakenP (Source.Quote.addr book.proof [image D]) c) xs) g) := by
  have e := ClosedUse.weakenEq book (address book xs) hg
  have form : Proof Δ (.eq (ClosedUse.form (image D)) (rendered (Ax.syntaxTerm D))) :=
    Ax.quote (Fin.cases .zero (Fin.cases .zero Fin.elim0)) D
  exact transport ((mapOne lowerCode e).eqTrans (lowerPass 1 (by decide) _ _ _)) (.refl _)
    (ClosedUse.intro book path (memTransport (.refl _) form mem))

def applyBook {args : List (Program 2)} (paths : Compare.BinderPaths q)
    (book : Closed (image D)) (path : Includes (ClosedUse.rule book) q)
    (hg : Proof Δ (.eq (.app c xs) g)) (ok : Ready Δ xs q g k args (Ax.syntaxTerm D)) :
    Proof Δ (rawAt q (.app (useClause D book k args c) xs) g) := by
  have src := fixedSyntax (Δ := Δ) xs D
  have atom := unaryComp (Source.render templates) _ xs src
  have pos := binaryComp .nodeCode _ _ xs atom hg
  have neg := binaryComp .nodeCode _ _ xs (fixedEq 8 atom) hg
  exact Orient.cutAt paths.cuts atom hg (useBook book path pos (presentHead _ _))
    (ok src neg (fun h => presentTail _ h) (presentHead _ _))

end TreeScan.Clauses
end TimeTravelZF.Aux.Replay.Numeric.Internal
