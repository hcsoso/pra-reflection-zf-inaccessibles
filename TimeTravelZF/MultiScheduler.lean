import TimeTravelZF.MultiBlock

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {test : Program 4}

def sends (N p g s c batch d : Term n) :=
  Formula.eq (.ternary emit N p (Anchor.packed g s c)) (pair batch d)

def sync (old : Synced Δ test p i g s c)
    (cmd : Proof Δ (sends ((source test).budget p) p g s c batch d))
    (play : Played Δ ((source test).budget p) g s batch h t)
    (pos : Proof Δ (nonzeroTerm (size batch))) :
    Synced Δ test p (.unary .succ i) h t d := by
  let D := source test
  let N := D.budget p
  have prev := Proof.conjLeft old.state
  have packed := componentsOf prev
  have instruction : Proof Δ (.eq (D.output p i) (pair batch d)) :=
    (mapThree emit (.refl _) (.refl _) prev).eqTrans cmd
  have tape : Proof Δ (.eq (D.batch p i) batch) :=
    (mapOne .leftCode instruction).eqTrans (pairFields.left _ _)
  have executed : Proof Δ (.eq (D.blockState p i) (.unary .succ t)) :=
    (mapThree Batch.runBlock (.refl _) packed.state tape).eqTrans play.exec
  have emission : D.Emission Δ p i :=
    ⟨anyTape _,liveEq (mapOne Lists.size tape.symmEq) pos,liveEq executed.symmEq (.succNotZero _)⟩
  have after := D.nextTape p i old.tape emission
  have head := (mapTwo Batch.extend packed.tape tape).eqTrans play.append
  have memory := (mapOne .rightCode instruction).eqTrans (pairFields.right _ _)
  have e := (successorEquation (Δ := Δ) boot emit i N p).eqTrans
    ((advancePacked _ _ _ _).eqTrans (mapTwo .pairCode head (mapTwo .pairCode executed memory)))
  have bound := withinTransport (mapOne Lists.size ((D.stepParts p i).tape.eqTrans head)) after.bound
  have legal := (D.savedStep (Δ := Δ) pairFields p i).eqTrans
    (D.scheduledSuccess p i after emission.succeeds)
  exact ⟨.conjIntro e (.conjIntro play.full bound),
    changeTape (successorEquation D.boot D.emit i N p) (D.nextHistory p i) after,
    D.nextLegal p i _ legal⟩

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
