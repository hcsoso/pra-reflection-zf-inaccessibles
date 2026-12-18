import TimeTravelZF.BoundarySupplyFetch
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

variable {term₀ : Aux.Num}

def exchange (board : Proof Δ (Identity.coherent k b))
    (phys : Proof Δ (Ledger.Floyd.physical (paged ar k b)))
    (same : Proof Δ (Return.same b x y))
    (old : Proof Δ (tracked k L (paged ar k b) d j x)) :
    Proof Δ (tracked k L (paged ar k b) d j y) := by
  have facts := Identity.read board same
  have hx := Proof.conjLeft facts
  have hy := Proof.conjLeft (Proof.conjRight facts)
  have rel := Projection.related (Prefix.Check.dotsEq ar k b) (Prefix.Check.dotsEq ar k b)
    hx hy (Proof.conjRight (Proof.conjRight facts))
  have eq : Proof Δ (Travel.Agreement.boundedSame (paged ar k b) x y) :=
    .conjIntro (Prefix.Check.live ar hx) (.conjIntro (Prefix.Check.live ar hy)
      (changeMem (mapOne .leftCode (Prefix.Check.graphEq ar k b)) same))
  have rest := Proof.conjRight old
  have pair := Proof.conjRight (Proof.conjRight rest)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft (.conjRight rest)) (.conjIntro (Ledger.moveTag rel (.conjLeft pair))
      (Ledger.Floyd.replaceRight phys (.conjRight pair) eq))))

/-- Read the saved parameter in both histories. The two representatives
may each have been replaced by an equal point in their own diagram. -/
def across (land : Proof Δ (.eq t (Merge.output k u b (Travel.fields a d v r y))))
    (par : Regularity.Parameter Δ k u b a v A B) :
    Proof Δ (Return.same t (image k u B) A) :=
  changeMem (Regularity.landed land).sameEq (par.back d r y)

def restore (N p log : Term n)
    (eq : Proof Δ (.eq (paged ar k b) (state k S u t q)))
    (board : Proof Δ (Identity.coherent k b))
    (same : Proof Δ (Return.same b x (Ledger.Facts.pt w a)))
    (value : Proof Δ (.eq j (Truth.value w term₀)))
    (owner : Proof Δ (inBoard k b (Bank.owner z)))
    (old : Proof Δ (tracked k L (paged ar k b) d j x)) :
    Proof Δ (reply N p (paged ar k b) log L w a (val (num term₀)) d (Truth.value w term₀) z) := by
  have row := changeRow value (.refl _) (exchange board (physicalOf eq) same old)
  have facts := Proof.conjRight (Proof.conjRight (Proof.conjRight row))
  exact makeReply N p log (diagOf eq) (read eq row) (Prefix.Check.live ar owner)
    (.conjLeft facts) (.conjRight facts)

def resumed (receiver : Term n) := Context.resume (note receiver)

def admitted (N p s log L w f x tree : Term n) :=
  Formula.conj (Context.usable N p s log w f x tree)
    (.conj (Ledger.TreeCheck.ok L s tree)
    (.conj (Inspect.ok s tree) (Geometry.ok L s tree)))

def admit (ef : Proof Δ (.eq f (Row.supply a b)))
    (ex : Proof Δ (.eq x (Bank.argument d j z)))
    (old : Proof Δ (reply N p s log L w a b d j z)) :
    Proof Δ (admitted N p s log L w f x (Bank.bodyTree w a b d j z)) := by
  have use := Proof.conjLeft old
  exact .conjIntro (.conjIntro (ProofTree.relabel (.refl _) ef.symmEq ex.symmEq
    (.conjLeft use)) (.conjRight use)) (.conjRight old)

def extend (tail : Proof Δ (Context.checks N p s log w ctx xs cs))
    (old : Proof Δ (admitted N p s log L w f x t)) :
    Proof Δ (Context.checks N p s log w (TreeScan.push f ctx)
      (TreeScan.push x xs) (TreeScan.push t cs)) :=
  Context.add tail (.conjLeft old)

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
