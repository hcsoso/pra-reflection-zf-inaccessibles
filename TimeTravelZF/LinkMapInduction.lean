import TimeTravelZF.LinkMapNumber

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Transport
variable {key other : Term n}
def establish (ih : Proof Δ (below N p s y z j a d u v key other l log k (address c h))) :
    Proof Δ (claim N p s y z j a d u v key other l log k c h) := by
  let P := premise N p s y z j a d u v key other l log k c h
  have src := branchAssumption (Δ := Δ) P
  have call := Proof.conjLeft src
  have rest := Proof.conjRight src
  have old := Proof.conjLeft rest
  have same := Proof.conjLeft (Proof.conjRight rest)
  have bound := Proof.conjRight (Proof.conjRight rest)
  have info := Cert.read old
  have ann := Archive.retarget (weak same) (carryAnnotation call (Proof.conjLeft info) bound)
  have ptr := Links.carry a u same (Proof.conjLeft (Proof.conjRight info))
  refine .impIntro (replaceTree (equation a u j c h) (make
    (.conjIntro ann (.conjIntro ptr (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))))
  exact descend (PRA.under _ (PRA.under P ih)) (PRA.under _ call) (PRA.under _ old)
    (PRA.under _ same) (PRA.under _ bound) assumeEq
  exact descendBody (PRA.under _ (PRA.under P ih)) (PRA.under _ call) (PRA.under _ old)
    (PRA.under _ same) (PRA.under _ bound) assumeEq
  exact descendNumber (PRA.under _ (PRA.under P ih)) (PRA.under _ call) (PRA.under _ old)
    (PRA.under _ same) (PRA.under _ bound) assumeEq

def next (ih : Proof Δ (below N p s y z j a d u v key other l log k i)) :
    Proof Δ (below N p s y z j a d u v key other l log k (.unary .succ i)) :=
  advance ih (establish ((mapTwo (Inputs.check test) (PairRange.allPairs i) (.refl _)).eqTrans ih))

def all (N p s y z j a d u v key other l log k i : Term n) :
    Proof Δ (below N p s y z j a d u v key other l log k i) := by
  let env := data N p s y z j a d u v key other l log k
  have shift : rise env = data (rise N) (rise p) (rise s) (rise y) (rise z) (rise j) (rise a) (rise d) (rise u) (rise v) (rise key) (rise other) (rise l) (rise log) (rise k) := by
    simp only [env,data,pair,rise,Term.rename_binary]
  let A := passes test (.var 0) (rise env)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test env
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (next (N := rise N) (p := rise p) (s := rise s) (y := rise y) (z := rise z) (j := rise j) (a := rise a) (d := rise d) (u := rise u) (v := rise v) (key := rise key) (other := rise other) (l := rise l) (log := rise log) (k := rise k)
        (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def carry (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f))) :
    Proof Δ (valid (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (tree a u j c h)) :=
  earlier (all N p s y z j a d u v key other l log k (.unary .succ (address c h))) (withinSelf _) call old same bound
end Transport
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
