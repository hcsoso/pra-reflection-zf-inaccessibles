import TimeTravelZF.TripAgreementImageScope
import TimeTravelZF.TripAgreementWidthSkeleton

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open Source.Skeleton (formP emit context instr)
open Separate (seed ready)
open Source.Quote Lowering ZF.Bisimulation

def emitContext (t : Tree) (m : Nat) (Γ : Ctx) (a b : Term n) :
    Proof Δ (.eq (TreeScan.ctx (lowered (.binary (emit seed m t Γ) a b)))
      (.binary (context seed m Γ) a b)) := by
  refine (lowerContext _).eqTrans ?_
  cases t <;> simp only [emit] <;> exact Stock.cellContextEq _ _ _ _ _ a b

def keepAt {P : Program 2} {xs : Fin 2 → Term n} (U G : Program 2)
    (child : Proof Δ (rawValid (.app P xs) d)) :
    Proof Δ (rawValid (.app (cellP 1 (fixed 1 U) G P (lit 0)) xs) d) := by
  have e := buildCell 1 (fixedEq 1 (Proof.refl (Δ := Δ) (.app U xs)))
    (.refl (.app G xs)) (.refl (.app P xs)) (numeralEquation xs 0)
  exact change ((mapOne lowerCode e).eqTrans (TreeScan.lowerPass 1 (by decide) _ _ _)).symmEq
    (.refl _) (keep child)

set_option maxHeartbeats 1600000 in
def emitWidth {b d : Term n} {m : Nat} (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k m)))
    (slots : Proof Δ (Internal.lower d (.numeral (1+m))))
    (t : Tree) (Γ : Ctx) (ok : t.check (1+m) 0 Γ = true)
    (scope : Scoped (1+m) 0 Γ) (good : ready m Γ t = true) :
    Proof Δ (rawValid (.binary (emit seed m t Γ) a b) d) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  let G := context seed m Γ
  let Fm := formP seed m
  cases t <;> simp only [Tree.check, Bool.and_eq_true, containsAt_iff, decide_eq_true_eq,
    selectable_iff] at ok <;> simp only [Separate.ready, Bool.and_eq_true] at good <;> try contradiction
  case keep Λ t =>
    exact keepAt (context seed m Λ) G
      (emitWidth (b := b) sc room slots t Λ ok.2 (fun B h => scope _ (ok.1 B h)) good.2)
  case cut A t u =>
    exact Emit.cutAt G (skeletonWidth (b := b) sc room slots A ok.1.1.1)
      (emitWidth (b := b) sc room slots t _ ok.1.2 (scope.cons ok.1.1) good.1)
      (emitWidth (b := b) sc room slots u _ ok.2 (scope.cons ok.1.1) good.2)
  case unpack A B t =>
    have fit := scope _ ok.1
    simp only [F.Fits,F.obj,F.num,Nat.max_le] at fit
    exact Emit.unpackAt (Fm A) (Fm B) G (emitWidth (b := b) sc room slots t _ ok.2
      ((scope.cons (A := B) ⟨fit.1.2,fit.2.2⟩).cons ⟨fit.1.1,fit.2.1⟩) good)
  case split A B t u =>
    have fit := scope _ ok.1.1
    simp only [F.Fits,F.obj,F.num,Nat.max_le] at fit
    have fa : A.Fits (1+m) 0 := ⟨fit.1.1,fit.2.1⟩
    have fb : B.Fits (1+m) 0 := ⟨fit.1.2,fit.2.2⟩
    exact Emit.split G (skeletonWidth (b := b) sc room slots A fa.1) (skeletonWidth (b := b) sc room slots B fb.1)
      (emitWidth (b := b) sc room slots t _ ok.1.2 (scope.cons fa) good.1)
      (emitWidth (b := b) sc room slots u _ ok.2 (scope.cons fb) good.2)
  case doubleNeg A t =>
    have fa : A.Fits (1+m) 0 := scope A.neg.neg ok.1
    exact Emit.double G (skeletonWidth (b := b) sc room slots A fa.1)
      (emitWidth (b := b) sc room slots t _ ok.2 (scope.cons fa) good)
  case witness A t =>
    have fit := scope _ ok.1
    simp only [F.Fits,F.obj,F.num] at fit
    have next : Proof Δ (Internal.lower (.unary .succ d) (Raise.plus k (m+1))) :=
      replaceBound (.refl _) (addSucc k (.numeral m)).symmEq (incBound room)
    exact Emit.witnessAt (formP seed (m+1) A) G (emitWidth (b := b) sc next (incBound slots) t _ ok.2
      (scope.liftObj.cons ⟨by omega,fit.2⟩) good.2)
  case instanceAt A j t =>
    have fit := fitsObjOpen (A := A) (m := 0) (scope A.ex.neg ok.1.2) ok.1.1
    have eq := (emitContext (Δ := Δ) t m ((A.inst j).neg :: Γ) a b).eqTrans
      (binaryComp .nodeCode _ G xs (fixedEq 8 (Proof.refl (.app (Fm (A.inst j)) xs))) (.refl _))
    exact Emit.instanceAt (formP seed (m+1) A) G (numeralEquation xs j)
      (extendBound slots (Raise.numeralLe (j+1) (1+m) ok.1.1)) eq
      (skeletonWidth (b := b) sc room slots (A.inst j) fit.1)
      (emitWidth (b := b) sc room slots t _ ok.2 (scope.cons fit) good.2)
  case insertFailures i j B =>
    simp only [decide_eq_true_eq] at good
    obtain ⟨rfl,rfl,rfl,rfl⟩ := good
    have next : Proof Δ (Internal.lower (.unary .succ d) (Raise.plus k 2)) :=
      replaceBound (.refl _) (addSucc k .one).symmEq (incBound room)
    have image := ImageScope.preserve (widen (Raise.scope (selectSlots (j := 0) (m := 2)
      (by decide)) .zero sc) next)
    have mem := Clauses.atomScope 1 (by decide)
      (incBound (fitOfGap (zeroAdd d))) (incBound slots)
    have fit : Proof Δ (fitsAt (.unary .succ d) (Separate.predicate a)) := formJoin mem image
    have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 _)
    have arg := binaryComp .pairCode _ _ xs (numeralEquation xs 1)
      (binaryComp .pairCode _ _ xs (numeralEquation xs 0) (Separate.rawMatrix sc e))
    exact Emit.scopedEnd (j := 18) (context seed 1 Γ) arg (insertLeaf _ _ _ fit)
  all_goals
    simp only [emit]
    exact Emit.endAt _ _ xs d (by decide) (by decide) (by decide) (by decide) (by decide)
termination_by structural t

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
