import TimeTravelZF.BoundarySupplyRestore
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

/-- Use the numeral recorded by the formula closure. This operation
works on a variable formula code inside PRA. -/
def rowLevel (w e : Term n) := Ledger.Facts.level w (joinCode 5 e .zero)

def bodyAt (arg w t i : Term n) (level₁ : Proof Δ (.eq j (rowLevel w e)))
    (pos : Proof Δ (validAt (Travel.Birth.count s) (Ledger.Facts.pt w i)))
    (h₁ : Proof Δ (Ledger.pairAt L s (Env.extended false w t) i j x y)) :
    let v := Env.extended false w t
    let f := joinCode 1 .zero (plus i .one)
    let g := joinCode 5 e .zero
    Proof Δ (Ledger.TreeCheck.ok L s (TreeScan.node (Cert.header (Row.supply i e) arg w .zero)
      (pairProof v f g x y (atom v f x) (atom v g y)) .zero)) := by
  have raw := mapTwo (Library.Partial.Walk.run true) (Proof.refl (joinCode 5 e (.zero : Term n)))
    (Proof.conjRight (Env.extendEq (Δ := Δ) false w t))
  have eq := level₁.eqTrans (Ledger.tailEqOf (Ledger.tailEqOf raw)).symmEq
  have row : Proof Δ (Ledger.Facts.entry L s (Env.extended false w t) (joinCode 5 e .zero) y) :=
    .conjIntro (inactive (by decide)) <| .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _
        (Ledger.Subject.change (mapTwo getDefault (.refl _) (ProofTree.rightField 5 _ _).symmEq)
          (.refl _) eq (.conjRight h₁))))))
  exact Ledger.TreeCheck.object (Ledger.TreeCheck.combine
    (Ledger.TreeCheck.leaf (by decide) (Ledger.memberEntry (Ledger.targetLive w t i pos) (.conjLeft h₁)))
    (Ledger.TreeCheck.leaf (by decide) row))

def makeAt (N p log : Term n) (value : Proof Δ (.eq j (rowLevel w e)))
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (row : Proof Δ (Prefix.Check.rowValue L s (.binary .add d j)
      (Prefix.Check.trace d j) j))
    (owner : Proof Δ (validAt (Travel.Birth.count s) (Bank.owner z)))
    (tag : Proof Δ (Ledger.tagged L s (Ledger.Facts.pt w a) Ledger.bank))
    (edge : Proof Δ (boundedEdge s (.binary .add d j) (Ledger.Facts.pt w a))) :
    Proof Δ (reply N p s log L w a e d j z) := by
  let pt := Term.binary .add d j
  let path := Bank.trace d j
  let left := tagTerm 1 (TreeScan.push (Bank.owner z) path)
  let right := tagTerm 1 path
  have payload := TraceOrder.packPayload (Bank.owner z) (Proof.conjLeft row) (Proof.conjRight row)
  have mem := Ledger.Member.introduce (Ledger.issue tag (Ledger.bankEdge (headEq _ _)))
    (Proof.conjLeft payload)
  have binding := Ledger.bind w (Proof.conjIntro mem (Proof.conjLeft row))
  have top := Proof.conjLeft edge
  have live := Env.enlarge (Bank.traceLive d j) top
  refine .conjIntro (Context.useExact (packObject .zero .zero (diag top)
    (combine .zero (Row.positiveLeaf (q := 1) (by decide)) (Row.positiveLeaf (q := 5) (by decide))))) ?_
  exact .conjIntro (bodyAt _ w pt a value (.conjLeft (.conjRight edge)) binding)
    (.conjIntro (Inspect.object (Inspect.combine
      (Inspect.leaf (by decide) (Atomic.ofMember (Row.certify (Env.extend owner live))))
      (Inspect.leaf (by decide) (Atomic.ofRow (Row.certify live)))))
      (Ledger.Seal.Full.supplyTree w pt a e left right (Bank.argument d j z)
        (.conjRight row) (.conjRight payload)))

def restoreAt (N p log : Term n)
    (eq : Proof Δ (.eq (paged ar k b) (state k S u t q)))
    (board : Proof Δ (Identity.coherent k b))
    (same : Proof Δ (Return.same b x (Ledger.Facts.pt w a)))
    (value : Proof Δ (.eq j v))
    (level₁ : Proof Δ (.eq v (rowLevel w e)))
    (owner : Proof Δ (inBoard k b (Bank.owner z)))
    (old : Proof Δ (tracked k L (paged ar k b) d j x)) :
    Proof Δ (reply N p (paged ar k b) log L w a e d v z) := by
  have row := changeRow value (.refl _) (exchange board (physicalOf eq) same old)
  have facts := Proof.conjRight (Proof.conjRight (Proof.conjRight row))
  exact makeAt N p log level₁ (diagOf eq) (read eq row) (Prefix.Check.live ar owner)
    (.conjLeft facts) (.conjRight facts)

end Paste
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
