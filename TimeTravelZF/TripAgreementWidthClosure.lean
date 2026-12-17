import TimeTravelZF.TripAgreementWidthBinderStep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan
namespace Compiler
open Lowering ZF.Bisimulation
open Source.Schema (single wrap addBinder universal repeatP)
open Source.Matrix (cons flipP witnessP)
open Close (allCode allScope inner outer innerEq outerEq codeZero codeStep runZero runStep first proofOf closed)


def pairOK (a l d : Term n) := Formula.conj (fitsAt d a) (rawValid l d)

def movePair (ea : Proof Δ (.eq a b)) (el : Proof Δ (.eq l r))
    (ek : Proof Δ (.eq k d)) (h : Proof Δ (pairOK a l k)) : Proof Δ (pairOK b r d) :=
  .conjIntro (liveEq (mapTwo scopedZF ek ea) (.conjLeft h)) (moveRaw el ek (.conjRight h))

def status (s a d : Term n) :=
  Formula.conj (.eq (first s) a) (pairOK a (proofOf s) d)

def advanceStatus {s : Term n}
    (h : Proof Δ (status s a (.unary .succ d))) :
    Proof Δ (status (.binary Source.Schema.advance s .zero) (allCode a) d) := by
  let xs : Fin 2 → Term n := Fin.cases s (Fin.cases .zero Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) s) := .equation (.proj 0 xs)
  have p := (unaryComp .leftCode _ xs x).eqTrans (Proof.conjLeft h)
  have l := unaryComp .rightCode _ xs x
  have old := Proof.conjRight h
  have sc := Proof.conjLeft old
  have next := binder p l sc (Proof.conjRight old)
  let f := addBinder (leftCode.apply₁ (.proj 0)) (rightCode.apply₁ (.proj 0))
  have e : Proof Δ (.eq (.binary Source.Schema.advance s .zero) (.binary .pairCode (allCode a) (.app f xs))) :=
    binaryComp .pairCode _ f xs (fixedEq 2 (fixedEq 4 (fixedEq 2 p))) (.refl _)
  have r := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .conjIntro ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
    (.conjIntro (allScope sc) (moveRaw r.symmEq (.refl _) next))

def moveStatus {u v b : Term n} (e : Proof Δ (.eq u v)) (f : Proof Δ (.eq a b))
    (h : Proof Δ (status u a d)) : Proof Δ (status v b d) :=
  .conjIntro ((mapOne .leftCode e.symmEq).eqTrans ((Proof.conjLeft h).eqTrans f))
    (movePair f (mapOne .rightCode e) (.refl _) (.conjRight h))


/-- After i of the k universal closures the original ambient width d
is still available, together with the k-i parameters yet to be closed. -/
def invariant (d a l k i : Term n) :=
  Formula.imp (Internal.lower k i) (status (Close.run i a l) (closed i a) (plus d (.binary .sub k i)))

def start (ok : Proof Δ (pairOK a l (plus d k))) : Proof Δ (invariant d a l k .zero) := by
  have e := runZero (Δ := Δ) a l
  have f := codeZero (Δ := Δ) a
  have u := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have v := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .impIntro (PRA.under _ (.conjIntro (u.eqTrans f.symmEq)
    (movePair f.symmEq v.symmEq (mapTwo .add (.refl d) (subZero _).symmEq) ok)))

def advance (ok : Proof Δ (invariant d a l k i)) :
    Proof Δ (invariant d a l k (.unary .succ i)) := by
  refine .impIntro ?_
  have lt : Proof (Internal.lower k (.unary .succ i) :: Δ)
      (Internal.lower k (.unary .succ i)) := assumeEq
  have old := Proof.impElim (PRA.under _ ok) (withinPrev lt)
  have pos := (Proof.impElim (zeroCases _) (diffLive lt)).eqTrans (mapOne .succ (subSucc k i).symmEq)
  have depth := (mapTwo .add (.refl d) pos).eqTrans (addSucc _ _)
  have h := advanceStatus (s := Close.run i a l) (a := closed i a)
    (.conjIntro (.conjLeft old) (movePair (.refl _) (.refl _) depth (.conjRight old)))
  exact moveStatus (runStep _ _ _).symmEq (codeStep _ _).symmEq h

def iterate (ok : Proof Δ (pairOK a l (plus d k))) :
    Proof Δ (pairOK (closed k a) (proofOf (Close.run k a l)) d) := by
  let A := invariant (rise d) (rise a) (rise l) (rise k) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))) ?_ ?_
    · simp only [A,invariant,status,pairOK,fitsAt,nonzeroTerm,rawValid,valid,WidthScan.run,key,reserve,plus,pair,
      lowered,first,proofOf,Close.run,closed,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact start ok
    · simp only [A,invariant,status,pairOK,fitsAt,nonzeroTerm,rawValid,valid,WidthScan.run,key,reserve,plus,pair,
      lowered,first,proofOf,Close.run,closed,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (d := rise d) (a := rise a) (l := rise l) (k := rise k) (i := .var 0)
        (.logical (.premise .zero)))
  have last : Proof Δ (invariant d a l k k) := by
    simpa only [A,invariant,status,pairOK,fitsAt,nonzeroTerm,rawValid,valid,WidthScan.run,key,reserve,plus,pair,
      lowered,first,proofOf,Close.run,closed,Internal.lower,Formula.neg,
      Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k h
  have depth := (mapTwo .add (Δ := Δ) (.refl d) (diffSelf k)).eqTrans (addZero d)
  exact movePair (.refl _) (.refl _) depth (.conjRight (.impElim last (withinSelf k)))

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
