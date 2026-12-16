import TimeTravelZF.CloseIteration

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Close
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (single wrap addBinder universal advance repeatP)
open Source.Matrix (cons flipP witnessP)
open Source.Clause (renderP)

variable {q : Program 3} {a i k d g l x y : Term n}

def iterate (paths : Paths q) (ok : Proof Δ (valid q a l k)) :
    Proof Δ (valid q (closed k a) (proofOf (run k a l)) .zero) := by
  let A := invariant q (rise a) (rise l) (rise k) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))) ?_ ?_
    · simp only [A,invariant,status,valid,fitsAt,nonzeroTerm,rawAt,provesAt,goalCtx,
      Single.one,push,rendered,negCode,lowered,first,proofOf,run,closed,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact start ok
    · simp only [A,invariant,status,valid,fitsAt,nonzeroTerm,rawAt,provesAt,goalCtx,
      Single.one,push,rendered,negCode,lowered,first,proofOf,run,closed,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step paths (a := rise a) (l := rise l) (k := rise k) (i := .var 0)
        (.logical (.premise .zero)))
  have last : Proof Δ (invariant q a l k k) := by
    simpa only [A,invariant,status,valid,fitsAt,nonzeroTerm,rawAt,provesAt,goalCtx,
      Single.one,push,rendered,negCode,lowered,first,proofOf,run,closed,Internal.lower,Formula.neg,
      Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k h
  exact move (.refl _) (.refl _) (diffSelf k) (.conjRight (.impElim last (withinSelf k)))

def finishEq (p f : Program 2) (k a g : Term n) :
    Proof Δ (.eq (.binary (Source.Schema.finishWith (repeatP Source.Schema.advance) p f)
      (.binary .pairCode k a) g) (proofOf (run k (.binary p a k) (.binary f a k)))) := by
  let xs : Fin 2 → Term n := Fin.cases (.binary .pairCode k a) (Fin.cases g Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) xs) (.binary .pairCode k a)) := .equation (.proj 0 xs)
  have u := (unaryComp .leftCode _ xs i).eqTrans (pairFields.left _ _)
  have v := (unaryComp .rightCode _ xs i).eqTrans (pairFields.right _ _)
  have startEq := binaryComp .pairCode _ _ xs (binaryComp p _ _ xs v u) (binaryComp f _ _ xs v u)
  exact unaryComp .rightCode _ xs (binaryComp (repeatP Source.Schema.advance) _ _ xs u startEq)

def assemble (paths : Paths q) (p f : Program 2) (a k g : Term n)
    (base : Proof Δ (valid q (.binary p a k) (.binary f a k) k))
    (mem : Proof Δ (present g (negCode (closed k (.binary p a k))))) :
    Proof Δ (rawAt q (.binary (Source.Schema.assemble p f) (.binary .pairCode k a) g) (translated g)) := by
  let xs : Fin 2 → Term n := Fin.cases (.binary .pairCode k a) (Fin.cases g Fin.elim0)
  have globalEq := unaryComp (Δ := Δ) (Source.ctx templates) (.proj 1) xs (.equation (.proj 1 xs))
  exact Single.weaken paths.keep (finishEq p f k a g) globalEq (translateMember mem)
    (.conjRight (iterate paths base))

end TreeScan.Close
end TimeTravelZF.Aux.Replay.Numeric.Internal
