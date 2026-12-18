import TimeTravelZF.BoundarySupplySite
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullPayload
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

open Travel.Agreement.ProofTree
open Travel.Birth (boundedEdge)
open Ledger.Seal

/-- The four checks consume the very same reply tree. The bank token
contains the original supporting owner. The target of the edge is the
current representative read from the object environment. -/
def reply (N p s log L w a b d j z : Term n) :=
  let tree := Bank.bodyTree w a b d j z
  Formula.conj (Context.usable N p s log w (Row.supply a b) (Bank.argument d j z) tree)
    (.conj (Ledger.TreeCheck.ok L s tree)
    (.conj (Inspect.ok s tree) (Geometry.ok L s tree)))

def makeReply (N p log : Term n) {term : Aux.Num}
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (row : Proof Δ (Prefix.Check.rowValue L s (.binary .add d (Truth.value w term))
      (Prefix.Check.trace d (Truth.value w term)) (Truth.value w term)))
    (owner : Proof Δ (validAt (Travel.Birth.count s) (Bank.owner z)))
    (tag : Proof Δ (Ledger.tagged L s (Ledger.Facts.pt w a) Ledger.bank))
    (edge : Proof Δ (boundedEdge s (.binary .add d (Truth.value w term)) (Ledger.Facts.pt w a))) :
    Proof Δ (reply N p s log L w a (val (num term)) d (Truth.value w term) z) := by
  let j := Truth.value w term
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
  exact .conjIntro (Ledger.body (a := term) _ w pt a (.conjLeft (.conjRight edge)) binding)
    (.conjIntro (Inspect.object (Inspect.combine
      (Inspect.leaf (by decide) (Atomic.ofMember (Row.certify (Env.extend owner live))))
      (Inspect.leaf (by decide) (Atomic.ofRow (Row.certify live)))))
      (Ledger.Seal.Full.supplyTree w pt a (val (num term)) left right (Bank.argument d j z)
        (.conjRight row) (.conjRight payload)))

def survives (M p j : Term n) (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k b y)) :
    Proof Δ (inBoard k (boardAt k M p b x j) y) :=
  replaceBound (Proof.conjRight (success M p j hx)).symmEq (.refl _)
    (withinNext (extendBound (fitOfGap (.refl (.binary .add (width k b) j))) hy))

def pageReader (k : Nat) : Program 2 := Inputs.Test.term (Prefix.Check.body k (.var 0))

def archive (k : Nat) (pages : Term n) := Travel.mapped (pageReader k) pages .zero

def snapshot (k : Nat) (pages b : Term n) := Prefix.Check.paged (archive k pages) k b

def pageEq (k : Nat) (b : Term n) :
    Proof Δ (.eq (.binary (pageReader k) b .zero) (Prefix.Check.body k b)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (args b .zero) (Prefix.Check.body k (.var 0))
  simp only [Prefix.Check.body,Prefix.Check.entries,mapped,indices,width,parts,pair,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at h
  exact h

def pageSlot (k : Nat) (B : Term n) (hit : Proof Δ (Travel.slot p i b)) :
    Proof Δ (Travel.slot (fst (snapshot k p B)) i (Prefix.Check.body k b)) :=
  (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans
    ((mappedSlot (pageReader k) .zero hit).eqTrans (mapOne .succ (pageEq k b)))

def pageSize (k : Nat) (p B : Term n) :
    Proof Δ (.eq (size (fst (snapshot k p B))) (size p)) :=
  (mapOne Lists.size (pairFields.left _ _)).eqTrans (View.mappedSize _ _ _)

def issued (N q M : Term n) {term : Aux.Num}
    (hx : Proof Δ (inBoard k b (Bank.base z))) (al : Proof Δ (aligned L p))
    (owner : Proof Δ (inBoard k b (Bank.owner z)))
    (roof : Proof Δ (ceiling k b (Bank.base z) W r))
    (bank : Proof Δ (Prefix.link k p b L W (Ledger.Facts.pt w a)
      (dot h .zero t c f) t Ledger.bank U)) :
    let j := Truth.value w term
    let B := boardAt k M p b (Bank.base z) j
    Proof Δ (reply N q (snapshot k (pagesAt k M p b (Bank.base z) j) B) (pagesAt k M p b (Bank.base z) j)
      (Prefix.tags L j) w a (val (num term)) (width k b) j z) := by
  let j := Truth.value w term
  have post := Prefix.fromStart M j hx bank
  have lower := Proof.impElim (.impElim (uniformBelow k M p b (Bank.base z) W r j) hx) roof
  have live := Numerals.active (success M p j hx)
  have upper := Proof.conjLeft (Proof.conjRight post)
  have edge := Prefix.composeAt hx live (Proof.conjLeft post) upper
    (Proof.conjRight (Proof.conjRight lower)) (Proof.conjLeft (Proof.conjRight (Proof.conjRight post)))
  let ar := archive k (pagesAt k M p b (Bank.base z) j)
  exact makeReply N q _ (Prefix.Check.diagonal ar M p j hx) (Prefix.Check.rowAt ar M j hx al)
    (Prefix.Check.live ar (survives M p j hx owner))
    (Prefix.Check.linkTag ar post) (Prefix.Check.edge ar live upper edge)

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
