import TimeTravelZF.BoundarySupplyAccepted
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
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening

def firstHistory (k : Nat) (rest : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    Proof Δ (.eq (now k (start k rest) g .one).first (indices (pivotAt k (header g)))) := by
  let g := Launch.SourceBudget.input k p
  let driver := SourceBudget.leading rest
  let pol := compile k driver
  let b := (here k driver g .zero).board
  have seed := (zeroEq (Δ := Δ) k pol g).eqTrans (seedEq _ _ _)
  have startRow := leftField (leftField (rightField seed))
  have pos := Ordinary.live (Proof.conjLeft (Launch.SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (roof .zero))) :=
    Launch.SourceBudget.firstCommand rest _ _
  have out := (emitDraw k cmd).eqTrans (drawEq (Frame.paid pos) plan)
  have written := Generate.first ((nextEq (Δ := Δ) k pol g .zero).eqTrans (updateEq _ _ _ _))
    (leftField out) (leftField (rightField out))
  have unchanged := leftField (leftField (rightField written))
  have step := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (afterFirst (Δ := Δ) k rest g)))
  exact step.eqTrans (unchanged.eqTrans startRow)

/-- The denial is built from the live reserve registers, independently
of the proof tree that will be checked against it. -/
def deny (frame deps : Program 3) : Program 3 :=
  let r := decode (n := 3) (.var 1)
  nodeCode.apply₂ (constNat 3 6) (pairCode.apply₂ (Inputs.Test.term r.key)
    (pairCode.apply₂ (Inputs.Test.term r.marker) (pairCode.apply₂ frame deps)))

def denyEq (frame deps : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (deny frame deps) .one v g)
      (Travel.denial (decode v).key (decode v).marker (.ternary frame .one v g)
        (.ternary deps .one v g))) := by
  let ys := triple (.one : Term n) v g
  have key := Inputs.Test.termEq (Δ := Δ) ys (decode (.var 1)).key
  have mark := Inputs.Test.termEq (Δ := Δ) ys (decode (.var 1)).marker
  simp only [decode,fst,snd,Term.subst_unary,Term.subst] at key mark
  exact binaryComp .nodeCode _ _ ys (numeralEquation ys 6) (binaryComp .pairCode _ _ ys key
    (binaryComp .pairCode _ _ ys mark (binaryComp .pairCode frame deps ys (.refl _) (.refl _))))

def firstEntry (k : Nat) (frame deps tail : Program 3) (v g : Term n) :
    let xs := Term.ternary (Leaf.entries k (deny frame deps) tail) .one v g
    Proof Δ (.eq (Env.get xs .zero)
      (Travel.denial (decode v).key (decode v).marker (.ternary frame .one v g)
        (.ternary deps .one v g))) :=
  (mapTwo getDefault (Leaf.entriesEq _ _ _ _ _) (.refl _)).eqTrans
    ((Env.first _ _).eqTrans (denyEq _ _ _ _))

def identify (ok : Proof Δ (History.ready k cfg src))
    (first : Proof Δ (.eq src.first (indices (pivotAt k cfg))))
    (use : Proof Δ (Context.usable cfg.budget q (snapshot k src.log src.board) log w
      (tagTerm 8 f) x receiver))
    (entry : Proof Δ (.eq x (Travel.denial src.key src.marker y z))) :
    Proof Δ (pointsToReserve k cfg src receiver) := by
  have ticket := Proof.conjLeft (Proof.conjLeft (Context.call use))
  have payload := (Proof.conjLeft ticket).symmEq.eqTrans entry
  have body := (Script.Scan.tailEq _ _).symmEq.eqTrans
    ((Ledger.tailEqOf payload).eqTrans (Script.Scan.tailEq _ _))
  have key := (pairFields.left _ _).symmEq.eqTrans (leftField body)
  have next := (pairFields.right _ _).symmEq.eqTrans (rightField body)
  have marker := (pairFields.left _ _).symmEq.eqTrans (leftField next)
  have pending := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  have live := (Denials.unpack (Proof.conjLeft pending)).live
  have hit := (mapTwo Lists.lookup (.refl _) key.symmEq).eqTrans live.key
  have history := (Paste.Route.historyEq (reserve ok) hit).eqTrans first
  have pivot := live.shape.length.symmEq.eqTrans
    ((mapOne Lists.size history).eqTrans (Travel.Birth.rangeSize _))
  exact .conjIntro key (.conjIntro marker pivot)

end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
