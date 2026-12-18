import TimeTravelZF.BoundaryBankTower
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals

def topPass (roof : Proof Δ (.eq (.binary (Machine.roof k) b W) .one))
    (edge : Proof Δ (mem (down b) (pair x W))) :
    Proof Δ (Grid.passes (Machine.topTest k) W (pair b x)) := by
  let ys := args W (pair b x)
  have arg : Proof Δ (.eq (.app (.proj 1) ys) (pair b x)) := .equation (.proj 1 ys)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) W) := .equation (.proj 0 ys)
  have brd := Target.left arg
  have test := (binaryComp (Machine.roof k) _ _ ys brd idx).eqTrans roof
  have graph := unaryComp .rightCode _ ys
    (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys brd))
  have e := binaryComp .pairCode _ _ ys (Target.right arg) idx
  exact Orient.selectYes test ((binaryComp Lists.member _ _ ys graph e).eqTrans edge)

def topMem (hw : Proof Δ (inBoard k b W))
    (roof : Proof Δ (.eq (.binary (Machine.roof k) b W) .one))
    (edge : Proof Δ (mem (down b) (pair x W))) :
    Proof Δ (mem (.binary (Machine.tops k) b x) W) := by
  let ys := args b x
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have eq := binaryComp (Lists.selectBy (Machine.topTest k)) _ .pairCode ys
    (unaryComp Lists.indices _ ys w) (.refl _)
  exact changeMem eq (selected (topPass roof edge) (indexMem hw))

def put (k : Nat) (M p b c x : Term n) :=
  afterBirth k M p b c (insertLabel k b x)

def underTop (M p c : Term n) (hw : Proof Δ (inBoard k b W))
    (roof : Proof Δ (.eq (.binary (Machine.roof k) b W) .one))
    (edge : Proof Δ (mem (down b) (pair x W))) :
    Proof Δ (mem (down (put k M p b c x)) (pair (width k b) W)) := by
  let ys := args b x
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have e := binaryComp .pairCode (.proj 1) _ ys (.equation (.proj 1 ys)) w
  have edges := binaryComp .nodeCode _ _ ys e
    (binaryComp Machine.fromSlot (Machine.tops k) _ ys (.refl _) w)
  exact downBirth M p c (level k b x) .zero (withinSelf _) (withinNext hw)
    (catRight _ (changeMem edges (memTail _ (Grid.rowMem _ (topMem hw roof edge)))))

def fresh (k : Nat) (M p b c x : Term n) :
    Proof Δ (inBoard k (put k M p b c x) (width k b)) :=
  replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinSelf _)

def label (i : Term n) := Travel.Agreement.ProofTree.Depth.Ledger.row i

def labelAt (i : Term n) (ok : Proof Δ (aligned L p)) :
    Proof Δ (Travel.slot (savedPage L (label i)) (size p) (label i)) :=
  (mapTwo Lists.lookup (.refl _) (.conjLeft ok)).eqTrans (Series.pageLast _ _)

/-- The right endpoint is always W. The left endpoint advances to the
new slot, while the old slot and its outgoing edge remain available. -/
structure Cursor (Δ : List (Formula n)) (k : Nat) (N p b L x : Term n) where
  bank : Facts Δ k N b
  tags : Proof Δ (aligned L p)
  live : Proof Δ (inBoard k b x)
  edge : Proof Δ (mem (down b) (pair x (.numeral (k+1))))

def start (h : Facts Δ k N b) (ok : Proof Δ (aligned L p)) :
    Cursor Δ k N p b L (.numeral k) := ⟨h, ok, h.hx, h.first⟩

def Cursor.next (old : Cursor Δ k N p b L x) (M c i : Term n) :
    Cursor Δ k N (savedPage p b) (put k M p b c x) (savedPage L (label i)) (width k b) :=
  ⟨old.bank.birth _ _ _ _ _ _, BankSeed.push old.tags _ _, fresh _ _ _ _ _ _,
    underTop _ _ _ old.bank.hw (ordinaryRoof old.bank.roof) old.edge⟩

def extend (old : Cursor Δ k N p b L x)
    (prev : Proof Δ (.eq (Permanent.run k m s a) (packed c (pair p b)))) :
    Proof Δ (.eq (Permanent.run k m s (cell (Permanent.insert x) a))
      (packed .one (pair (savedPage p b) (put k m p b c x)))) :=
  Permanent.step prev (insertPlan old.live)

end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
