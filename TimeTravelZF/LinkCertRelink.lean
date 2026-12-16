import TimeTravelZF.LinkCertCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
def relinkStep (link : Archive.Link N s out)
    (ih : Proof Δ (below (world N p s) (world N p out) w w i)) :
    Proof Δ (below (world N p s) (world N p out) w w (.unary .succ i)) := by
  refine advance ih (.impIntro ?_)
  let P := valid (world N p s) w (formula i) (physical i) i
  have old := branchAssumption (Δ := Δ) P
  have loc := read old
  exact .conjRight (atNode (PRA.under P ih) old (Archive.relink link (.conjLeft loc))
    (.conjLeft (.conjRight loc)))

def allRelink (link : Archive.Link (rise N) (rise s) (rise out)) (p w i : Term n) :
    Proof Δ (below (world N p s) (world N p out) w w i) := by
  let z := base (world N p s) (world N p out) w w
  have shift : rise z = base (world (rise N) (rise p) (rise s))
      (world (rise N) (rise p) (rise out)) (rise w) (rise w) := by
    simp only [z,base,world,pair,rise,Term.rename_binary]
  let A := passes check5 (.var 0) (rise z)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty check5 z
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (relinkStep (p := rise p) (w := rise w) (i := .var 0) link assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def relinkRow (link : Archive.Link (rise N) (rise s) (rise out))
    (h : Proof Δ (row testRow (pair (world N p s) w) f x c)) :
    Proof Δ (row testRow (pair (world N p out) w) f x c) := by
  have a := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans h)
  rw [instRow] at a
  have b := earlier (allRelink link p w (.unary .succ c)) (withinSelf _) a
  rw [← instRow] at b
  exact (rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give b)

def relocate (link : Archive.Link (rise N) (rise s) (rise out))
    (old : Proof Δ (covers (world N p s) w ctx xs kids)) :
    Proof Δ (covers (world N p out) w ctx xs kids) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (relinkRow link (atRow (PRA.under _ old) assumeEq)))
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
