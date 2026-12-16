import TimeTravelZF.LinkVaultDynamicProjectCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Project
variable {op : Program 2}
def establish (ih : Proof Δ (below op k u v (index f r h s g t))) :
    Proof Δ (claim op f r h s g t k u v) := by
  let P := Formula.eq f h
  let Q := conditions op f r s g t k u v
  have e : Proof (P :: Δ) (.eq (index f r f s g t) (index f r h s g t)) :=
    mapTwo .pairCode (.refl _) (mapTwo .pairCode (mapTwo .pairCode assumeEq (.refl _)) (.refl _))
  have prior := (mapTwo (Inputs.check (test op)) e (.refl _)).eqTrans (PRA.under P ih)
  exact .impIntro (.impIntro (Frame.agree (make (PRA.under Q prior) (branchAssumption Q))))

def next (ih : Proof Δ (below op k u v i)) : Proof Δ (below op k u v (.unary .succ i)) := by
  have z := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst (snd i)))
    (PairRange.allPairs (snd (snd i)))).eqTrans (PairRange.allPairs (snd i))
  have idx := (mapTwo .pairCode (PairRange.allPairs (fst i)) z).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst i)) (r := snd (fst i))
    (h := fst (fst (snd i))) (s := snd (fst (snd i))) (g := fst (snd (snd i))) (t := snd (snd (snd i)))
    ((mapTwo (Inputs.check (test op)) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq op _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give one)
  exact (Inputs.yes ((mapTwo (test op) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (op : Program 2) (k u v i : Term n) : Proof Δ (below op k u v i) := by
  let e := env k u v
  let A := passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = env (rise k) (rise u) (rise v) := by simp only [e,env,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next (op := op) (k := rise k) (u := rise u) (v := rise v) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def invariant (op : Program 2) (f b w : Term n) :
    Proof Δ (.eq (Walk.code w f) (Walk.code w (.binary (Commute.targetRename op) f b))) := by
  let g := Term.binary (Commute.targetRename op) f b
  let m := Env.nums w
  let u := pair f m
  let v := pair g m
  have ok := pack (Commute.launch (Δ := Δ) op f b).symmEq (withinSelf f)
    (Rename.initial f m) (Rename.initial g m)
    ((Walk.beginAt f m).depth.eqTrans (Walk.beginAt g m).depth.symmEq)
    ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)
  have eq := earlier (all op (Rename.key f b) u v (.unary .succ (index f f f f g g))) (withinSelf _) ok
  exact (Walk.start true f m).eqTrans (eq.eqTrans (Walk.start true g m).symmEq)
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
