import TimeTravelZF.BoundarySupplyLanding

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


def boundOf (hit : Proof Δ (Return.ordinary k b x a)) : Proof Δ (inBoard k b x) := by
  let t := Term.binary .sub x (.numeral k)
  have le := ordinaryBound hit
  have live := Grid.inside ((Return.readEq b le).symmEq.eqTrans hit)
  have inc := (addSucc (Δ := Δ) (.numeral k) t).eqTrans (mapOne .succ le)
  have total := (addAssoc (Δ := Δ) (.numeral k) (.unary .succ t)
    (.binary .sub (size (fst b)) (.unary .succ t))).eqTrans (mapTwo .add (.refl _) live)
  exact replaceBound (Permanent.widthEq _ _).symmEq inc (fitOfGap total)

def fromRegion (ar : Term n) (reg : Proof Δ (registered k N p b receiver u l A B c C D))
    (hx : Proof Δ (inBoard k u x)) (low : Proof Δ (Internal.lower l (level k u x))) :
    Proof Δ (boundedEdge (state k ar u b (data N receiver l A B c C D)) x
      (image k u (secondDot receiver))) := by
  have marker := (ChoiceBatch.unpack reg).marker
  exact guarded ar _ _ _ _ hx (boundOf marker) (replaceBound (ordinaryLevel marker).symmEq (.refl _) low)

def pivotBridge (ar : Term n) (reg : Proof Δ (registered k N p b receiver u l A B c C D)) :
    Proof Δ (boundedEdge (state k ar u b (data N receiver l A B c C D)) (original receiver)
      (image k u (secondDot receiver))) := by
  have pivot := (ChoiceBatch.unpack reg).pivot
  exact fromRegion ar reg (boundOf pivot) (replaceBound (.refl _) (ordinaryLevel pivot).symmEq
    (withinSelf l))

def observed (k : Nat) (policy : Program 3)
    (g i L w a j u receiver l A B c C D index : Term n) :=
  let src := now k policy g i
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let base := offset u (width k (debit src.board))
  let bank := image k u (Ledger.Facts.pt w a)
  let s := snapshot k dst.log dst.board
  let labels := Prefix.tags L j
  Formula.conj (landed k policy g i receiver u l A B c C D)
    (.conj (boundedEdge s (original receiver) (image k u (secondDot receiver)))
    (.conj (tracked k labels s base j bank)
    (.conj (Prefix.Check.bankReply labels s base j bank)
      (Prefix.Check.lowerReply labels s base j index))))

def observe (index : Term n)
    (ok : Proof Δ (pre k (now k policy g i) L w a z W r h t m f U))
    (res : Proof Δ (result k policy g i L w a b j z log))
    (ticket : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (cmd : Proof Δ (.eq (action k policy g (.unary .succ i))
      (word k (now k policy g (.unary .succ i)) receiver H))) :
    Proof Δ (observed k policy g i L w a j u receiver l A B c C D index) := by
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight res))
  have mid := move (viewEq k (.conjLeft rows) (.conjLeft (.conjRight rows))) (issuedAt (header g) j ok)
  have land := landing ticket cmd
  have eq := viewEq k (Proof.conjLeft land) (Proof.conjRight land)
  have target := move eq (transfer u (data (header g).budget receiver l A B c C D) mid)
  have bridge := Travel.Birth.moveEdge eq (pivotBridge _ (Proof.conjLeft ticket))
  exact .conjIntro land (.conjIntro bridge (.conjIntro target
    (.conjIntro (bank eq target) (earlier index eq target))))

def atOpening (index : Term n)
    (init : Proof Δ (conditions k PC EnvCode Values fallback p idx term depth nums Γ))
    (res : Proof Δ (played log k PC EnvCode Values fallback p idx term))
    (ticket : Proof Δ (receipt k (dispatchAt k PC EnvCode Values fallback) (SourceBudget.input k p)
      .one receiver u l A B c C D))
    (cmd : let pol := dispatchAt k PC EnvCode Values fallback
           let g := SourceBudget.input k p
           Proof Δ (.eq (action k pol g two) (word k (now k pol g two) receiver H))) :
    let pol := dispatchAt k PC EnvCode Values fallback
    let g := SourceBudget.input k p
    let w := Term.ternary EnvCode .one (reg k pol g .one) g
    Proof Δ (observed k pol g .one (pad labels 5) w (.numeral idx) (Truth.value w term)
      u receiver l A B c C D index) := by
  let next := route PC EnvCode Values fallback
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let xs := Term.ternary Values .one v g
  have token : Proof Δ (.eq (bankToken pc xs idx) (tokenShape k)) :=
    Travel.Exit.getEq (Proof.conjLeft (Proof.conjRight init))
  have valid := atCut next p token (Proof.conjRight (Proof.conjRight init))
  exact observe index valid (.conjRight (.conjRight res)) ticket cmd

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
