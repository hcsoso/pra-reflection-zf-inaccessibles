import TimeTravelZF.ScopeFormation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def firstField := tailP.apply₁ (.proj 0 : Program 2)
def secondField := headP.apply₁ (.proj 0 : Program 2)
def formulaBranches (j : Nat) : Program 2 :=
  let l := leftCode.apply₁ secondField
  let r := rightCode.apply₁ secondField
  let read := fun x : Program 2 => readTable.apply₃ (.proj 0) (.proj 1) x
  let u := read l
  let v := read r
  let w := read secondField
  match j with
  | 0 | 1 => succ.apply₁ (succ.apply₁ (ifLt l r r l))
  | 2 => w
  | 3 => ifZero.apply₃ u (.zero 2) (ifZero.apply₃ v (.zero 2) (ifLt u v v u))
  | 4 => ifLt w (constNat 2 2) w (pred.apply₁ w)
  | _ => .zero 2

def formulaArgs (a : Term n) : Fin 2 → Term n :=
  Fin.cases a (Fin.cases (.unary (table arityStep) a) Fin.elim0)

def arityOpen (a : Term n) :
    Proof Δ (.eq (arity a) (.ternary .ifZero a .zero
      (.app (Script.Scan.dispatch formulaBranches 5 firstField) (formulaArgs a)))) := by
  let xs := formulaArgs a
  exact (Unary.courseEq arityStep a).eqTrans
    (ternaryComp .ifZero (.proj 0) (.zero 2) (Script.Scan.dispatch formulaBranches 5 firstField) xs
      (.equation (.proj 0 xs)) (.equation (.zero xs)) (.refl _))

def syntaxTag (a : Term n) :
    Proof Δ (.eq (.app firstField (formulaArgs a)) (hd a)) := by
  let xs := formulaArgs a
  have x : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  exact (unaryComp tailP _ xs x).eqTrans
    (unaryComp .leftCode .pred (Fin.cases a Fin.elim0) (.refl _))

def syntaxBody (a : Term n) :
    Proof Δ (.eq (.app secondField (formulaArgs a)) (tl a)) := by
  let xs := formulaArgs a
  have x : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  exact (unaryComp headP _ xs x).eqTrans
    (unaryComp .rightCode .pred (Fin.cases a Fin.elim0) (.refl _))

def byFormula {d a : Term n} {R : Formula n} (ok : Proof Δ (fitsAt d a))
    (cases : ∀ j, j < 5 → Proof Δ (.imp (.eq a (tagTerm j (tl a))) R)) : Proof Δ R := by
  have ar := liveEq (arityOpen a) (needLive (toValue ok))
  have live := needLive ar
  have body := liveEq (passLive live) ar
  refine byTag 5 formulaBranches firstField (formulaArgs a) body ?_
  intro j lt
  let E := Formula.eq (.app firstField (formulaArgs a)) (.numeral j)
  have tag := (syntaxTag (Δ := E :: Δ) a).symmEq.eqTrans (assumeEq : Proof (E :: Δ) E)
  have e := (PairRange.nonempty (PRA.under E live)).symmEq.eqTrans
    (mapTwo .nodeCode tag (.refl _))
  exact .impIntro (.impElim (PRA.under _ (cases j lt)) e)

def syntaxPair (j : Nat) (a : Term n) :
    Proof Δ (.eq (tagTerm j a) (joinCode j (.unary .leftCode a) (.unary .rightCode a))) :=
  mapTwo .nodeCode (.refl _) (PairRange.allPairs a).symmEq

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
