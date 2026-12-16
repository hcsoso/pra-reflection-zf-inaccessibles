import TimeTravelZF.MultiBank

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def path (i : Term n) := tagTerm 2 (pair (plus i .one) .zero)
def commonTarget (i j : Term n) :=
  tagTerm 10 (tagTerm 9 (pair (tagTerm 3 .zero) (tagTerm 9 (pair (path i) (path j)))))

def commonArg (m : Term n) :=
  let y := plus m .one
  let atom := tagTerm 0 (.zero : Term n)
  tagTerm 3 (pair y (tagTerm 2 (pair (tagTerm 1 (push y .zero)) (tagTerm 2 (pair atom atom)))))

variable {ys : Fin 3 → Term n}

def commonPlan (h : Info Δ ys x m (pair i j) ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg (commonTarget i j)) (denial y r frame deps))) :
    Proof Δ (.eq (.app Plans.commonPlan ys) (request (Birth.tape x .one) y r frame deps (commonArg m))) := by
  have z := numeralEquation (Δ := Δ) ys 0
  have o := oneEq (Δ := Δ) ys
  have a := binaryComp .add _ _ ys (firstField h.body) o
  have b := binaryComp .add _ _ ys (secondField h.body) o
  have paths := fixedEq 9 (binaryComp .pairCode _ _ ys
    (fixedEq 2 (binaryComp .pairCode _ _ ys a z)) (fixedEq 2 (binaryComp .pairCode _ _ ys b z)))
  have dst := fixedEq 10 (fixedEq 9 (binaryComp .pairCode _ _ ys (fixedEq 3 z) paths))
  have idx := binaryComp .add _ _ ys h.width o
  have atom := fixedEq 0 z
  have proof := fixedEq 2 (binaryComp .pairCode _ _ ys
    (fixedEq 1 (binaryComp .nodeCode _ _ ys idx z))
    (fixedEq 2 (binaryComp .pairCode _ _ ys atom atom)))
  have draw := fixedEq 0 (binaryComp .pairCode _ _ ys h.base o)
  exact h.answer dst sel (binaryComp .nodeCode _ _ ys draw z)
    (fixedEq 3 (binaryComp .pairCode _ _ ys idx proof))

def leaf (op : Nat) (d ctx pc w xs : Term n) := ctl .zero op d ctx .zero .zero pc w xs

def commonEmit (N p g s pc w : Term n)
    (sel : Proof Δ (Exit.selected ctx xs (neg (commonTarget i j)) (denial y r frame deps))) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (leaf 17 (pair i j) ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (request (Birth.tape (index s g) .one) y r frame deps (commonArg (Birth.count s))))) := by
  have h := route (Δ := Δ) N (tableAt p) g s .zero 17 (pair i j) ctx .zero .zero pc w xs
  exact planned N p g s .zero 17 (pair i j) ctx .zero .zero pc w xs (prep := Plans.commonPlan)
    (h.draw (by decide) (by decide) (h.hit (.refl _))) (commonPlan (info _ _ _ _ _ _ _) sel)

def bankEmit (N p g s pc w : Term n)
    (sel : Proof Δ (Exit.selected ctx xs (neg Fresh.banks) (denial y r frame deps))) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (leaf 21 .zero ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (request (bankTape (index s g) (Birth.count s)) y r frame deps (bankArg (Birth.count s))))) := by
  have h := route (Δ := Δ) N (tableAt p) g s .zero 21 .zero ctx .zero .zero pc w xs
  exact planned N p g s .zero 21 .zero ctx .zero .zero pc w xs (prep := Plans.bankPlan)
    (h.draw (by decide) (by decide) (h.miss 17 (by decide) (h.hit (.refl _))))
    (bankPlan (info _ _ _ _ _ _ _) sel)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
