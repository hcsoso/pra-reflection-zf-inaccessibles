import TimeTravelZF.KeepStage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def tapeLaw : Law where
  claim g _ _ := good g
  free _ _ _ := .eq _ _
  subst := by intros; simp only [good,Formula.subst,Term.subst_binary,Term.subst_unary]

def tapeRules : tapeLaw.Rules where
  nil _ _ := goodNil
  cons x g _ _ ih := goodCons x g ih

def anyTape (g : Term n) : Proof Δ (good g) :=
  tapeLaw.prove tapeRules g .zero .zero

def positiveBatch (e : Proof Δ (.eq (plus x y) (.unary .succ x))) :
    Proof Δ (nonzeroTerm y) := by
  have h := (cancelFirst (Δ := Δ) x y).symmEq.eqTrans (mapTwo .sub e (.refl x))
  exact liveEq h.symmEq (diffLive (withinSelf (.unary .succ x)))

variable (test : Program 4)

def emission
    (old : Proof Δ (onTape ((source test).budget p) p i g s c))
    (fresh : Proof Δ (onTape ((source test).budget p) p (.unary .succ i) (push m g) t d)) :
    (source test).Emission Δ p i := by
  let D := source test
  have next := (successorEquation (Δ := Δ) boot emit i (D.budget p) p).symmEq.eqTrans
    (Proof.conjLeft fresh)
  have before := componentsOf (Proof.conjLeft old)
  have after := componentsOf next
  have parts := D.stepParts (Δ := Δ) p i
  have batch := anyTape (Δ := Δ) (D.batch p i)
  have length := Proof.conjLeft (batchExtension (D.budget p) (tapeOf (D.stage p i)) i _ batch)
  have append := parts.tape.symmEq.eqTrans after.tape
  have e := (mapTwo .add (mapOne Lists.size before.tape.symmEq) (.refl (size (D.batch p i)))).eqTrans
    (length.symmEq.eqTrans ((mapOne Lists.size append).eqTrans (sizeCons _ _)))
  exact ⟨batch,positiveBatch e,liveEq (after.state.symmEq.eqTrans parts.state) (.succNotZero t)⟩

def scheduled
    (old : Proof Δ (onTape ((source test).budget p) p i g s c))
    (fresh : Proof Δ (onTape ((source test).budget p) p (.unary .succ i) (push m g) t d))
    (tape : TapeFrame Δ ((source test).budget p) i ((source test).stage p i)
      ((source test).past p i)) :
    let r := (source test).result p i
    Proof Δ (.eq r (.unary .succ (.unary .pred r))) := by
  have out := emission test old fresh
  exact (source test).scheduledSuccess p i ((source test).nextTape p i tape out) out.succeeds

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
