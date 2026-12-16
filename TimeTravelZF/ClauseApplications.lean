import TimeTravelZF.ClauseBooks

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

open Source.Clause (symmClosed congrClosed symmBody Rel)

def reverseProof (h : Compare.BinderPaths q) (path : Includes (ClosedUse.rule symmClosed) q) :
    Orient.Reverse q := by
  intro n Γ xs i j c x y g hi hj hg pos neg
  let A := symmBody 0 1
  exact applyBook (args := [i,j]) (k := 1) h symmClosed path hg
    (supply (m := 0) h A.ex (by decide) Term.numeral hi
      (supply (m := 1) h A (by decide) (ZF.push x Term.numeral) hj
        (done (more h.toPaths pos (lastNeg h.toPaths neg)))))

def directProof (h : Compare.BinderPaths q)
    (path : ∀ s : Rel, Includes (ClosedUse.rule (congrClosed s)) q) :
    Orient.Direct q := by
  intro n Γ xs i j k l c a b x y g s hi hj hk hl hg fst snd pos neg
  let A := Source.Clause.body s 0 1 2 3
  let one := ZF.push y Term.numeral
  let two := ZF.push x one
  let three := ZF.push b two
  have sc : A.Scoped 4 := by cases s <;> decide
  have sc1 := (ZF.Formula.scoped_ex 3 A).mpr sc
  have sc2 := (ZF.Formula.scoped_ex 2 A.ex).mpr sc1
  have sc3 := (ZF.Formula.scoped_ex 1 A.ex.ex).mpr sc2
  refine applyBook (args := [l,k,j,i]) (k := 3) h (congrClosed s) (path s) hg
    (supply h A.ex.ex.ex sc3 Term.numeral hl (supply h A.ex.ex sc2 one hk
      (supply h A.ex sc1 two hj (supply h A sc three hi (done ?_)))))
  cases s <;> exact more h.toPaths fst (more h.toPaths snd
    (more h.toPaths pos (lastNeg h.toPaths neg)))

def books (extra : Program 3) :=
  eitherP (ClosedUse.rule symmClosed) (eitherP (ClosedUse.rule (congrClosed .eq))
    (eitherP (ClosedUse.rule (congrClosed .mem)) extra))

def checker (extra : Program 3) := Compare.checker (books extra)

def moreRules {f extra : Program 3} (path : Includes f extra) : Includes f (checker extra) :=
  Close.more (.second (.second (.second (.second path))))

def rules (extra : Program 3) : Orient.Rules (checker extra) where
  paths := diagonalPaths _
  rev := reverseProof (Compare.binderPaths (books extra)) (Close.more (.second (.first .here)))
  direct := directProof (Compare.binderPaths (books extra)) (fun s => by
    cases s with
    | eq => exact Close.more (.second (.second (.first .here)))
    | mem => exact Close.more (.second (.second (.second (.first .here)))))

end TreeScan.Clauses
end TimeTravelZF.Aux.Replay.Numeric.Internal
