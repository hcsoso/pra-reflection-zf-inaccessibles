import TimeTravelZF.BoundarySupplyLevel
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

variable {index Y : Term n} {term₀ : Aux.Num}

/-- The local obligations of a typed call. The old parameter and the
current one can use different representatives and different variable
indices. Neither equality below is an assumption on the output board. -/
def compatibleCall (b u C receiver w a r I Y : Term n) (term term₀ : Aux.Num) :=
  Formula.conj (.eq (source receiver) (Row.supply r (val (num term₀))))
    (.conj (.eq (Truth.value w term) (Truth.value (resumed receiver) term₀))
    (.conj (Internal.lower (original receiver) (.unary .succ I))
    (.conj (Travel.slot C I Y)
    (.conj (Return.same u I (Ledger.Facts.pt (resumed receiver) r))
      (Return.same b Y (Ledger.Facts.pt w a))))))

def matched (state₁ : Proof Δ (Identity.state k p b))
    (reg₁ : Proof Δ (registered k N p b receiver u l A B c C D))
    (match₁ : Proof Δ (compatibleCall b u C receiver w a r I Y term term₀)) :
    Regularity.Parameter Δ k u b (dot l .one A c C)
      (dot l .one A N (indices (original receiver)))
      (Ledger.Facts.pt (resumed receiver) r) (Ledger.Facts.pt w a) := by
  have link := ChoiceBatch.unpack reg₁
  have pair := Proof.conjRight (Proof.conjRight match₁)
  have eq := Proof.conjRight (Proof.conjRight pair)
  have page := Identity.page (Proof.conjRight state₁) link.past
  have left := Identity.read (Proof.conjLeft page) (Proof.conjLeft eq)
  have right := Identity.read (Proof.conjLeft (Proof.conjLeft state₁)) (Proof.conjRight eq)
  exact ⟨I,I,Y,⟨.conjLeft left,.conjLeft right,
    Reserve.entry l A N (Travel.Agreement.rangeSlot (.conjLeft pair)),
    Reserve.entry l A c (.conjLeft (.conjRight pair))⟩,
    .conjLeft (.conjRight left),.conjLeft (.conjRight right),.conjLeft eq,.conjRight eq⟩

def receivedAt (k : Nat) (policy : Program 3) (g i L w z log u receiver r : Term n)
    (term : Aux.Num) (e v : Term n) :=
  let src := now k policy g i
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let d := width k (debit src.board)
  let j := Truth.value w term
  let w₀ := resumed receiver
  let x := Term.ternary (sendAt k) (reg k policy g (.unary .succ i)) receiver (Bank.argument d j z)
  let tree := Bank.bodyTree w₀ r e (offset u d) v (token k u z)
  admitted (header g).budget (snd (snd g)) (snapshot k dst.log dst.board) log (Prefix.tags L j)
    w₀ (source receiver) x tree

def concludeAt
    (ticket : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (post : Proof Δ (done k (header g) (now k policy g (.unary .succ i))
      (now k policy g (.unary .succ (.unary .succ i)))))
    (sent : Proof Δ (handoff k policy g i L w a z log u index receiver l A B c C D term))
    (shape : Proof Δ (.eq (source receiver) (Row.supply r e)))
    (value : Proof Δ (.eq (Truth.value w term) v))
    (level₁ : Proof Δ (.eq v (rowLevel (resumed receiver) e)))
    (same : Proof Δ (Return.same (now k policy g (.unary .succ (.unary .succ i))).board
      (image k u (Ledger.Facts.pt w a)) (Ledger.Facts.pt (resumed receiver) r))) :
    Proof Δ (receivedAt k policy g i L w z log u receiver r term e v) := by
  let src := now k policy g i
  let mid := now k policy g (.unary .succ i)
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let d := width k (debit src.board)
  let j := Truth.value w term
  have good := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft post)))
  have link := Proof.conjLeft ticket
  have delivered₁ := Proof.conjLeft sent
  have seen := Proof.conjLeft delivered₁
  have land := Proof.conjLeft seen
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight seen))
  have kept := Proof.conjLeft (Proof.conjRight delivered₁)
  have owner := Proof.conjLeft (Proof.conjRight kept)
  have eq := viewEq k (Proof.conjLeft land) (Proof.conjRight land)
  have proof := restoreAt (header g).budget (snd (snd g)) log eq good same value level₁ owner row
  have delta := (numbers k u w term).symmEq.eqTrans value
  have arg := (emitArgument (Bank.argument d j z) link).eqTrans
    (Proof.conjRight (Proof.conjRight sent))
  have path := Ledger.traceEq (offset u d) delta
  have first := mapTwo .nodeCode (.refl (Term.numeral 1))
    (mapTwo .nodeCode (.refl (Bank.owner (token k u z))) path)
  have second := mapTwo .nodeCode (.refl (Term.numeral 1)) path
  have inner := mapTwo .nodeCode (.refl (Term.numeral 2)) (mapTwo .pairCode first second)
  exact admit shape (arg.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (mapTwo .add (.refl _) delta) inner))) proof

def received (k : Nat) (policy : Program 3) (g i L w z log u receiver r : Term n)
    (term term₀ : Aux.Num) :=
  receivedAt k policy g i L w z log u receiver r term (val (num term₀))
    (Truth.value (resumed receiver) term₀)

def conclude
    (ticket : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (post : Proof Δ (done k (header g) (now k policy g (.unary .succ i))
      (now k policy g (.unary .succ (.unary .succ i)))))
    (sent : Proof Δ (handoff k policy g i L w a z log u index receiver l A B c C D term))
    (shape : Proof Δ (.eq (source receiver) (Row.supply r (val (num term₀)))))
    (value : Proof Δ (.eq (Truth.value w term) (Truth.value (resumed receiver) term₀)))
    (same : Proof Δ (Return.same (now k policy g (.unary .succ (.unary .succ i))).board
      (image k u (Ledger.Facts.pt w a)) (Ledger.Facts.pt (resumed receiver) r))) :
    Proof Δ (received k policy g i L w z log u receiver r term term₀) :=
  concludeAt ticket post sent shape value (Ledger.Facts.closeRow _ .zero term₀).symmEq same

def receive
    (old : Proof Δ (result k policy g i L w a b (Truth.value w term) z log))
    (ticket : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (post : Proof Δ (done k (header g) (now k policy g (.unary .succ i))
      (now k policy g (.unary .succ (.unary .succ i)))))
    (sent : Proof Δ (handoff k policy g i L w a z log u index receiver l A B c C D term))
    (match₁ : Proof Δ (compatibleCall (now k policy g (.unary .succ i)).board u C receiver w a r I Y term term₀)) :
    Proof Δ (received k policy g i L w z log u receiver r term term₀) := by
  have midState := Proof.conjRight (Proof.conjLeft (Proof.conjLeft (Proof.conjRight old)))
  have par := matched midState (Proof.conjLeft ticket) match₁
  have land := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft sent))
  exact conclude ticket post sent (.conjLeft match₁) (.conjLeft (.conjRight match₁))
    (across (Proof.conjRight land) par)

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
