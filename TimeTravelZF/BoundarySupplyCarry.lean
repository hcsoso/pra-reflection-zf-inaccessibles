import TimeTravelZF.BoundarySupplyFrame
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

variable {index : Term n}

/-- The environment and token remain available for the next copy. The
logical row index is recomputed in that environment at every return. -/
def support (k : Nat) (ar b L w a d z : Term n) (term : Aux.Num) :=
  Formula.conj (Travel.slot (Env.obj w) a (Ledger.Facts.pt w a))
    (.conj (inBoard k b (Bank.owner z))
      (tracked k L (paged ar k b) d (Truth.value w term) (Ledger.Facts.pt w a)))

def selfSlot (hit : Proof Δ (Travel.slot (Env.obj w) a x)) :
    Proof Δ (Travel.slot (Env.obj w) a (Ledger.Facts.pt w a)) :=
  hit.eqTrans (mapOne .succ (Inputs.value hit).symmEq)

def retain (u q : Term n) {term : Aux.Num}
    (hit : Proof Δ (Travel.slot (Env.obj w) a x))
    (owner : Proof Δ (inBoard k b (Bank.owner z)))
    (row : Proof Δ (tracked k L (state k ar u b q) d (Truth.value w term)
      (image k u (Ledger.Facts.pt w a)))) :
    Proof Δ (support k ar (Merge.output k u b q) L (frame k u w) a d (token k u z) term) :=
  .conjIntro (selfSlot (binding k u hit))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ (ownerEq k u z).symmEq) (moved u q owner))
      (changeRow (numbers k u w term) (point k u hit) row))

def again (N p log u q : Term n) {term : Aux.Num}
    (old : Proof Δ (support k ar b L w a d z term)) :
    Proof Δ (.conj (support k ar (Merge.output k u b q) L (frame k u w) a (offset u d)
      (token k u z) term)
      (copiedReply k N p log L (state k ar u b q) u w a (offset u d) z term)) := by
  have row := transfer u q (Proof.conjRight (Proof.conjRight old))
  have owner := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro (retain u q (.conjLeft old) owner row)
    (rebuild N p log (.refl _) (.conjLeft old) owner row)

def delivered (k : Nat) (policy : Program 3) (g i L w a z log u index receiver l A B c C D : Term n)
    (term : Aux.Num) :=
  let src := now k policy g i
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let d := offset u (width k (debit src.board))
  let j := Truth.value w term
  let tags := Prefix.tags L j
  Formula.conj (observed k policy g i L w a j u receiver l A B c C D index)
    (.conj (support k (archive k dst.log) dst.board tags (frame k u w) a d (token k u z) term)
      (copiedReply k (header g).budget (snd (snd g)) log tags (snapshot k dst.log dst.board)
        u w a d z term))

def deliver {term : Aux.Num}
    (ok : Proof Δ (pre k (now k policy g i) L w a z W r h t m f U))
    (hit : Proof Δ (Travel.slot (Env.obj w) a x))
    (res : Proof Δ (result k policy g i L w a b (Truth.value w term) z log))
    (seen : Proof Δ (observed k policy g i L w a (Truth.value w term) u receiver l A B c C D index)) :
    Proof Δ (delivered k policy g i L w a z log u index receiver l A B c C D term) := by
  let mid := now k policy g (.unary .succ i)
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let q := data (header g).budget receiver l A B c C D
  have hx := chargedLive (Proof.conjRight (Proof.conjLeft ok))
  have own := Proof.conjLeft (Proof.conjRight (Proof.conjRight ok))
  have matchMid := Proof.conjLeft (Proof.conjRight (Proof.conjRight res))
  have board := Proof.conjLeft (Proof.conjRight matchMid)
  have owner : Proof Δ (inBoard k mid.board (Bank.owner z)) :=
    replaceBound (mapOne (Machine.width k) board.symmEq) (.refl _)
      (survives (header g).budget (now k policy g i).log (Truth.value w term) hx own)
  have land := Proof.conjLeft seen
  have eq := viewEq k (Proof.conjLeft land) (Proof.conjRight land)
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjRight seen))
  have live := replaceBound (mapOne (Machine.width k) (Proof.conjRight land).symmEq)
    (mapOne .succ (ownerEq k u z).symmEq) (moved u q owner)
  exact .conjIntro seen (.conjIntro
    (.conjIntro (selfSlot (binding k u hit)) (.conjIntro live
      (changeRow (numbers k u w term) (point k u hit) row)))
    (rebuild _ _ _ eq hit owner row))

def openReply
    (init : Proof Δ (conditions k PC EnvCode Values fallback p idx term depth nums Γ))
    (res : Proof Δ (played log k PC EnvCode Values fallback p idx term))
    (seen : let pol := dispatchAt k PC EnvCode Values fallback
            let g := SourceBudget.input k p
            let w := Term.ternary EnvCode .one (reg k pol g .one) g
            Proof Δ (observed k pol g .one (pad labels 5) w (.numeral idx) (Truth.value w term)
              u receiver l A B c C D index)) :
    let pol := dispatchAt k PC EnvCode Values fallback
    let g := SourceBudget.input k p
    let v := cutReg k PC EnvCode Values fallback p
    let pc := Term.ternary PC .one v g
    let w := Term.ternary EnvCode .one v g
    let xs := Term.ternary Values .one v g
    Proof Δ (delivered k pol g .one (pad labels 5) w (.numeral idx) (bankToken pc xs idx) log u index
      receiver l A B c C D term) := by
  let next := route PC EnvCode Values fallback
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let xs := Term.ternary Values .one v g
  have shape : Proof Δ (.eq (bankToken pc xs idx) (tokenShape k)) :=
    Travel.Exit.getEq (Proof.conjLeft (Proof.conjRight init))
  have hit := Proof.conjRight (Proof.conjRight init)
  exact deliver (atCut next p shape hit) hit (.conjRight (.conjRight res)) seen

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
