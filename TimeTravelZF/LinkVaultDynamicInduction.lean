import TimeTravelZF.LinkVaultDynamicNode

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
def establish (ih : Proof Δ (below src u v (addr f r g t))) :
    Proof Δ (claim src f r g t u v) := by
  let P := Formula.eq f g
  let Q := guard f r t u v
  have e : Proof (P :: Δ) (.eq (key f r t) (addr f r g t)) :=
    mapTwo .pairCode (.refl _) (mapTwo .pairCode assumeEq (.refl _))
  have prior := (mapTwo (Inputs.check (test src)) e (.refl _)).eqTrans (PRA.under P ih)
  exact .impIntro (.impIntro (agree (ready (PRA.under Q prior) (branchAssumption Q))))

def next (ih : Proof Δ (below src u v i)) : Proof Δ (below src u v (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst i))
    (PairRange.allPairs (snd i))).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst i)) (r := snd (fst i)) (g := fst (snd i)) (t := snd (snd i))
    ((mapTwo (Inputs.check (test src)) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq src _ _ _ _ _ _).eqTrans ((Test.correct _ (free src)).give one)
  exact (Inputs.yes ((mapTwo (test src) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (src : Bool) (u v i : Term n) : Proof Δ (below src u v i) := by
  let e := pair u v
  let A := passes (test src) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test src) e
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = pair (rise u) (rise v) := by simp only [e,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next (src := src) (u := rise u) (v := rise v) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def independent (src : Bool) (L : Rename.Room Δ f r u) (B : Rename.Room Δ f t v)
    (depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v t)))
    (param : Proof Δ (.eq (snd u) (snd v))) : Proof Δ (agreesAt src f r t u v) :=
  earlier (all src u v (.unary .succ (key f r t))) (withinSelf _) (pack L B depth param)

def restart (src : Bool) (room : Rename.Room Δ f r (pair r v)) :
    Proof Δ (.eq (Walk.entry src f r (pair r v)) (.binary (Walk.run src) f v)) :=
  (independent src room (Rename.initial f v)
    ((Walk.beginAt r v).depth.eqTrans (Walk.beginAt f v).depth.symmEq)
    ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)).eqTrans
      (Walk.start src f v).symmEq
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
