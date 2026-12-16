import TimeTravelZF.LinkVerified

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

variable {driver : Program 4}

def Verified.extend (old : Verified Δ driver p i g s x ctx pc w xs a book log refs)
    (F : Formula n) : Verified (F :: Δ) driver p i g s x ctx pc w xs a book log refs := by
  have ready := old.run.state.checked.state
  have sync := ready.site.sync
  have tape := sync.tape
  have lifted : Synced (F :: Δ) driver p i g s (child x pc w xs) :=
    ⟨PRA.under F sync.state,⟨PRA.under F tape.valid,PRA.under F tape.bound,
      PRA.under F tape.past,PRA.under F tape.board⟩,PRA.under F sync.legal⟩
  have newReady : Funding.Ready (F :: Δ) driver p i g s x pc w xs :=
    ⟨⟨lifted,PRA.under F ready.site.here⟩,
      ⟨PRA.under F ready.funds.localBound,PRA.under F ready.funds.globalBound⟩⟩
  exact ⟨⟨⟨⟨newReady,PRA.under F old.run.state.checked.inputs⟩,PRA.under F old.run.state.pages⟩,
    PRA.under F old.run.history,PRA.under F old.run.active⟩,PRA.under F old.sites,PRA.under F old.tree⟩

def Verified.rewrite (old : Verified Δ driver p i g s x ctx pc w xs a book log refs)
    (e : Proof Δ (.eq x y)) : Verified Δ driver p i g s y ctx pc w xs a book log refs := by
  have ready := old.run.state.checked.state
  have sync := ready.site.sync
  have control := mapTwo .pairCode (mapTwo .nodeCode e (.refl pc)) (.refl (pair w xs))
  have packed := mapTwo .pairCode (.refl g) (mapTwo .pairCode (.refl (.unary .succ s)) control)
  have changed : Synced Δ driver p i g s (child y pc w xs) :=
    ⟨.conjIntro ((Proof.conjLeft sync.state).eqTrans packed) (.conjRight sync.state),
     sync.tape,sync.legal⟩
  have here := ready.site.here.eqTrans (mapTwo Lists.append (mapOne tableCode e)
    (.refl (tailAt (tableAt p) pc x)))
  have data := mapOne Numeric.scan e
  have costEq := mapTwo .add (.refl (.numeral 5))
    (mapTwo .mul (.refl (.numeral 4)) (mapOne .leftCode data))
  have demEq := mapOne .leftCode (mapOne .rightCode data)
  have newReady : Funding.Ready Δ driver p i g s y pc w xs :=
    ⟨⟨changed,place here⟩,⟨replaceBound (.refl _) costEq ready.funds.localBound,
      replaceBound (.refl _) demEq ready.funds.globalBound⟩⟩
  exact ⟨⟨⟨⟨newReady,old.run.state.checked.inputs⟩,old.run.state.pages⟩,
    old.run.history,old.run.active⟩,old.sites,TreeScan.transport e.symmEq (.refl _) old.tree⟩

def rewriteEnabled {test q : Program 3} (e : Proof Δ (.eq x y))
    (en : Proof Δ (enabled test q x ctx)) : Proof Δ (enabled test q y ctx) := by
  have predEq := mapOne .pred e.symmEq
  have front := mapOne .rightCode (mapOne .rightCode (mapOne .leftCode predEq))
  have tailEq := mapOne .rightCode predEq
  exact .conjIntro (front.eqTrans (.conjLeft en)) ((mapThree test e.symmEq
    (mapOne (TreeScan.scan q) (mapOne .leftCode tailEq))
    (mapOne (TreeScan.scan q) (mapOne .rightCode tailEq))).eqTrans (.conjRight en))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
