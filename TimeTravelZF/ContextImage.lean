import TimeTravelZF.ContextWalk

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def imageP (f : Program 1) :=
  (Lists.fold (.zero 1) (Source.contextStep f)).apply₂ (.proj 0) (.zero 1)

def imageOf (f : Program 1) (g : Term n) := Term.unary (imageP f) g

def imageEq (f : Program 1) (g : Term n) : Proof Δ (.eq (imageOf f g)
    (.binary (Lists.fold (.zero 1) (Source.contextStep f)) g .zero)) := by
  let xs : Fin 1 → Term n := Fin.cases g Fin.elim0
  exact binaryComp _ (.proj 0) (.zero 1) xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def imageNil (f : Program 1) : Proof Δ (.eq (imageOf f .zero) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  exact (imageEq f .zero).eqTrans ((foldNil _ _ _).eqTrans z)

def imageCons (f : Program 1) (h g : Term n) :
    Proof Δ (.eq (imageOf f (push h g)) (push (.unary f h) (imageOf f g))) := by
  let xs := input h (.binary (Lists.fold (.zero 1) (Source.contextStep f)) g .zero) .zero
  have step := binaryComp (Δ := Δ) .nodeCode _ (.proj 1) xs
    (unaryComp f (.proj 0) xs (.equation (.proj 0 xs))) (.equation (.proj 1 xs))
  exact (imageEq _ _).eqTrans ((foldCons _ _ _ _ _).eqTrans
    (step.eqTrans (mapTwo .nodeCode (.refl _) (imageEq f g).symmEq)))

def memTransport {g h a b : Term n} (gl : Proof Δ (.eq g h))
    (ab : Proof Δ (.eq a b)) (mem : Proof Δ (present h b)) : Proof Δ (present g a) :=
  (mapTwo .contextMember gl ab).eqTrans mem

def memLive {g a : Term n} (h : Proof Δ (present g a)) : Proof Δ (nonzeroTerm g) :=
  .impIntro (.impElim (.succNotZero .zero) ((PRA.under _ h.symmEq).eqTrans
    ((mapTwo .contextMember assumeEq (.refl a)).eqTrans (memberNil a))))

def missing (f : Program 1) (g a : Term n) :=
  Formula.conj (present g a) (present (imageOf f g) (.unary f a)).neg

def moveMissing (f : Program 1) {g t a : Term n}
    (h : Proof Δ (missing f g a)) (e : Proof Δ (.eq t (tl g))) :
    Proof Δ (missing f t a) := by
  have live := memLive (Proof.conjLeft h)
  have node := PairRange.nonempty live
  have cell := (mapTwo .nodeCode (.refl (hd g)) e).eqTrans node
  have mem := memTransport cell (.refl a) (Proof.conjLeft h)
  have mapped := (mapOne (imageP f) cell.symmEq).eqTrans (imageCons f (hd g) t)
  refine memberCases (h := hd g) (g := t) mem ?_ ?_
  · refine .impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight h)) ?_))
    exact memTransport (PRA.under _ mapped) (mapOne f assumeEq.symmEq) (presentHead _ _)
  · refine .impIntro (.conjIntro assumeEq (.impIntro ?_))
    exact .impElim (PRA.under _ (PRA.under _ (Proof.conjRight h)))
      (memTransport (PRA.under _ (PRA.under _ mapped)) (.refl _)
        (presentTail _ assumeEq))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
