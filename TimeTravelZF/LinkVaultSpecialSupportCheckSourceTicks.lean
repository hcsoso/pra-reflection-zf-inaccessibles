import TimeTravelZF.LinkVaultSpecialSupportCheckSource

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
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
def blank : Program 1 := Birth.appendOne.apply₂ (.proj 0) (.zero 1)
def pad (g k : Term n) := Term.binary (walk blank) k g

def padNext (g k : Term n) :
    Proof Δ (.eq (pad g (inc k)) (snoc (pad g k) .zero)) := by
  let ys : Fin 1 → Term n := Fin.cases (pad g k) Fin.elim0
  exact (walkSucc blank k g).eqTrans ((binaryComp Birth.appendOne (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))).eqTrans (Birth.appendEq _ _))

def padKeep (k : Term n) (h : Proof Δ (Travel.slot g i x)) :
    Proof Δ (Travel.slot (pad g k) i x) := by
  let a := Term.binary Lists.lookup (pad (rise g) (.var 0)) (rise i)
  let b := Term.unary .succ (rise x)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,pad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (walkZero blank g) (.refl _)).eqTrans h
    · simp only [a,b,pad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Lists.lookup (padNext (rise g) (.var 0)) (.refl _)).eqTrans
        (Birth.keep _ assumeEq)
  simpa only [a,b,pad,Travel.slot,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def padSize (g k : Term n) : Proof Δ (.eq (size (pad g k)) (plus (size g) k)) := by
  let a := size (pad (rise g) (.var 0))
  let b := plus (rise (size g)) (.var 0)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,pad,size,plus,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (walkZero blank g)).eqTrans (addZero _).symmEq
    · simp only [a,b,pad,size,plus,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (padNext (rise g) (.var 0))).eqTrans
        ((Birth.length _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (addSucc _ _).symmEq))
  simpa only [a,b,pad,size,plus,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def timeNext (N s t : Term n) :
    Proof Δ (.eq (clock (born N s t)) (inc (clock s))) :=
  (mapOne Lists.size (Birth.archive N s t)).eqTrans (Birth.length _ _)

def timeRun {q : Program 3} (G : Growth q) (k : Term n)
    (start : Proof Δ (.eq (.ternary q .zero t N) s)) :
    Proof Δ (.eq (clock (.ternary q k t N)) (plus (clock s) k)) := by
  let a := clock (.ternary q (.var 0) (rise t) (rise N))
  let b := plus (rise (clock s)) (.var 0)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,clock,size,plus,fst,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (mapOne .leftCode start)).eqTrans (addZero _).symmEq
    · simp only [a,b,clock,size,plus,fst,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (mapOne .leftCode (G.step (rise N) (rise t) (.var 0)).2)).eqTrans
        ((timeNext _ _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (addSucc _ _).symmEq))
  simpa only [a,b,clock,size,plus,fst,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def timeDraw (N s x k : Term n) :
    Proof Δ (.eq (clock (output N s x k)) (plus (plus (clock s) k) k)) := by
  have m := (timeRun (Δ := Δ) growIns k (beginIns N s x k)).eqTrans
    (mapTwo .add (mapOne Lists.size (preparePages N s x k)) (.refl _))
  exact (timeRun growLoop k (loopZero N (mid N s x k))).eqTrans (mapTwo .add m (.refl _))
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
