import TimeTravelZF.LinkLiftTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Retype
def conjunction (ih : Proof Δ (below N p s log k (Transport.address c h)))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) (tag : Proof Δ (.eq (hd h) (.numeral 9))) :
    Proof Δ (Transport.pairFacts (world N p s) (pair log k) h x
      (Transport.child c h (prior c h) (lhs c) (Transport.firstTarget h))
      (Transport.child c h (prior c h) (rhs c) (rhs h))) := by
  have limits := Transport.descent (Proof.conjLeft old) tag
  have F := exposePair ((Proof.conjLeft (weak same)).eqTrans tag)
  have H := exposePair tag
  have parts := ordered (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have both := childrenAt (relabel F (.refl _) old)
  have data := Proof.conjRight both
  have L := earlier ih (Proof.conjLeft limits) (Proof.conjLeft data) (Proof.conjLeft parts)
  have R := earlier ih (Proof.conjRight limits) (Proof.conjRight data) (Proof.conjRight parts)
  have redirect := mapThree .readTable (.refl (Transport.address c h)) (.refl (prior c h))
    (mapTwo .pairCode (.refl (lhs c)) (Transport.targetPair tag))
  have A := Transport.replaceTree (redirect.eqTrans (readChild (Proof.conjLeft limits))) L
  have B := Transport.replaceTree (readChild (Proof.conjRight limits)) R
  exact .conjIntro (.conjLeft both) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft B) (.conjIntro (.conjRight A) (.conjRight B))))

def witnessBody (ih : Proof Δ (below N p s log k (Transport.address c h)))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) (tag : Proof Δ (.eq (hd h) (.numeral 10))) :
    Proof Δ (Transport.witnessFacts (world N p s) (pair log k) h x
      (Transport.child c h (prior c h) (lhs c) (Transport.firstTarget h))) := by
  have src := (Proof.conjLeft (weak same)).eqTrans tag
  have F := Transport.unpackTag src
  have H := Transport.unpackTag tag
  have part := Signature.unbind (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := Transport.openBody old src
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have redirect := mapThree .readTable (.refl (Transport.address c h)) (.refl (prior c h))
    (mapTwo .pairCode (.refl (lhs c)) (Transport.targetBody tag))
  exact .conjIntro (.conjLeft data) (Transport.replaceTree (redirect.eqTrans (readChild lt))
    (earlier ih lt (Proof.conjRight data) part))

def numericalBody (ih : Proof Δ (below N p s log k (Transport.address c h)))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) (tag : Proof Δ (.eq (hd h) (.numeral 11))) :
    Proof Δ (Transport.numberFacts (world N p s) (pair log k) h x
      (Transport.child c h (prior c h) (lhs c) (Transport.firstTarget h))) := by
  have src := (Proof.conjLeft (weak same)).eqTrans tag
  have F := Transport.numberTag src
  have H := Transport.numberTag tag
  have part := Signature.unbindNumber (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := Transport.openNumber old src
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have redirect := mapThree .readTable (.refl (Transport.address c h)) (.refl (prior c h))
    (mapTwo .pairCode (.refl (lhs c)) (Transport.targetNumber tag))
  exact .conjIntro (.conjLeft data) (Transport.replaceTree (redirect.eqTrans (readChild lt))
    (earlier ih lt (Proof.conjRight data) part))

def establish (ih : Proof Δ (below N p s log k (Transport.address c h))) :
    Proof Δ (claim N p s log k c h) := by
  let P := valid (world N p s) (pair log k) (formula c) (physical c) c
  let Q := compatible (formula c) h
  have old := PRA.under Q (branchAssumption (Δ := Δ) P)
  have same := branchAssumption (Δ := P :: Δ) Q
  have info := Cert.read old
  have ann := Archive.retarget (weak same) (Proof.conjLeft info)
  have ptr := link same (Proof.conjLeft (Proof.conjRight info))
  have prev := PRA.under Q (PRA.under P ih)
  refine .impIntro (.impIntro (Transport.replaceTree (equation c h) (make
    (.conjIntro ann (.conjIntro ptr (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))))))
  exact conjunction (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) assumeEq
  exact witnessBody (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) assumeEq
  exact numericalBody (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) assumeEq

def next (ih : Proof Δ (below N p s log k i)) :
    Proof Δ (below N p s log k (.unary .succ i)) :=
  advance ih (establish ((mapTwo (Inputs.check test) (PairRange.allPairs i) (.refl _)).eqTrans ih))

def all (N p s log k i : Term n) :
    Proof Δ (below N p s log k i) := by
  let e := env N p s log k
  have shift : rise e = env (rise N) (rise p) (rise s) (rise log) (rise k) := by
    simp only [e,env,pair,rise,Term.rename_binary]
  let A := passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (next (N := rise N) (p := rise p) (s := rise s) (log := rise log) (k := rise k)
        (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def retype (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h)) :
    Proof Δ (valid (world N p s) (pair log k) h x (tree c h)) :=
  earlier (all N p s log k (.unary .succ (Transport.address c h))) (withinSelf _) old same
end Retype
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
