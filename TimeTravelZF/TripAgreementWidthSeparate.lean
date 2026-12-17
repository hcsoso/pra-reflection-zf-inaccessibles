import TimeTravelZF.TripAgreementWidthEmit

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
open Source.Skeleton (formP raw dummy)
open Separate (seed initialCtx rawProof)
open ObjectWalk.DiagonalRead (accepts)
open Source.Schema (extract)

def rawSeparation (d k a : Term n) (sc : Proof Δ (fitsAt (Ax.limit 7 k) a)) :
    Proof Δ (rawValid (.binary rawProof a k) (.unary .succ (plus d k))) := by
  have le : Proof Δ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  have fit := liveEq (mapTwo scopedZF (Raise.addBump k 1) (.refl _)) sc
  have room := replaceBound (.refl _) (addZero (.unary .succ k)).symmEq (incBound le)
  exact emitWidth (m := 0) fit room (incBound (fitOfGap (zeroAdd _))) Source.Skeleton.raw.erase
    initialCtx Source.Skeleton.raw.checked (by
      intro A h
      obtain rfl := List.mem_singleton.mp h
      decide) Separate.readyRaw

def extractedWidth (d k a : Term n) (sc : Proof Δ (fitsAt (Ax.limit 7 k) a)) :
    Proof Δ (accepts (.unary .succ (plus d k)) (.binary (fixed 10 (Source.Schema.extract rawProof)) a k)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)
  let A := TimeTravelZF.Aux.separation 0 dummy
  have le : Proof Δ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  have fit := liveEq (mapTwo scopedZF (Raise.addBump k 1) (.refl _)) sc
  have room := replaceBound (.refl _) (addZero (.unary .succ k)).symmEq (incBound le)
  have checked := Separate.rawChecked (.zero 3) sc
    (show Proof Δ (.eq (.app (.proj 0) xs) a) from .equation (.proj 0 xs))
  have e := Separate.initialEq sc
    (show Proof Δ (.eq (.app (.proj 0) xs) a) from .equation (.proj 0 xs))
  have h := (binaryComp .nodeCode _ (constNat 2 0) xs (fixedEq 8 (Proof.refl (Δ := Δ) (.app (formP seed 0 A) xs)))
    (numeralEquation xs 0))
  have r := Close.singletonEq (fixedEq 8 (fixedEq 10 (Separate.pull checked).symmEq))
  have v := (mapOne .leftCode (mapOne .pred (h.symmEq.eqTrans (e.eqTrans r))))
  have heads := (headEq _ _).symmEq.eqTrans (v.eqTrans (headEq _ _))
  have eq := (tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred heads)).eqTrans (tailEq _ _))
  exact recodeForm ((fixedEq 10 (Proof.refl (.app (Source.Schema.extract rawProof) xs))).eqTrans eq.symmEq)
    (skeletonWidth (m := 0) fit room (incBound (fitOfGap (zeroAdd _))) A (by decide))

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
