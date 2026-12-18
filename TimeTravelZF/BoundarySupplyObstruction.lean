import TimeTravelZF.InaccessibleGame
import TimeTravelZF.Game

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.BridgeExample

/-- A one-boundary board displayed with its permanent roof first. -/
def display (b : Board) : Game.Board :=
  ⟨⟨true,0,0,[]⟩ :: b.dots.map (fun d => ⟨d.roof,d.tick,d.credit,d.hist⟩),
    b.graph,0,none⟩

def before := draw 1 1 (seed 1 1) [.roof 0,.roof 0]

def virtual := before.bind fun s =>
  Game.tripBoard 1 ⟨s.pages.map display,display s.now⟩ 1 2 1 2 1

def physical := before.bind fun s => travel 1 1 s 1 2 2 1

/- Both trips pass their independent guards. The copied marker has a
strict self-edge only in the ZF return. The marker is an ordinary slot. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem discrepancy :
    virtual.map (fun b => b.below 4 4) = some true ∧
    physical.map (fun s => s.now.below 3 3) = some false := by
  decide +kernel

end TimeTravelZF.Inaccessible.Deduction.Permanent.BridgeExample
