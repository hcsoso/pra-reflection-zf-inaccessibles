import TimeTravelZF.LinkCertReplay

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def scope (log : Term n) := pair log (size log)
def growStep (ih : Proof Δ (below s s (scope log) (scope (snoc log x)) i)) :
    Proof Δ (below s s (scope log) (scope (snoc log x)) (.unary .succ i)) := by
  refine advance ih (.impIntro ?_)
  let P := valid s (scope log) (formula i) (physical i) i
  have old := branchAssumption (Δ := Δ) P
  have loc := read old
  have bound := replaceBound (Δ := P :: Δ) (Birth.length log x).symmEq (.refl _)
    (withinNext (withinSelf _))
  have link := promoteRow (appendRow x (Proof.conjLeft (Proof.conjRight loc))) bound
  exact .conjRight (atNode (PRA.under P ih) old (.conjLeft loc) link)

def allGrow (s log x i : Term n) :
    Proof Δ (below s s (scope log) (scope (snoc log x)) i) := by
  let z := base s s (scope log) (scope (snoc log x))
  have shift : rise z = base (rise s) (rise s) (scope (rise log)) (scope (snoc (rise log) (rise x))) := by
    simp only [z,base,scope,size,snoc,push,pair,rise,Term.rename_binary,Term.rename_unary,Term.rename_zero]
  let A := passes check5 (.var 0) (rise z)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty check5 z
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (growStep (s := rise s) (log := rise log) (x := rise x) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def growEntry (y : Term n) (h : Proof Δ (row testRow (pair s (scope log)) f x c)) :
    Proof Δ (row testRow (pair s (scope (snoc log y))) f x c) := by
  have a := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans h)
  rw [instRow] at a
  have b := earlier (allGrow s log y (.unary .succ c)) (withinSelf _) a
  rw [← instRow] at b
  exact (rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give b)

def growList (y : Term n) (old : Proof Δ (covers s (scope log) ctx xs kids)) :
    Proof Δ (covers s (scope (snoc log y)) ctx xs kids) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (growEntry y (atRow (PRA.under _ old) assumeEq)))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
