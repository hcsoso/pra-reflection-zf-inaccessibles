import TimeTravelZF.BoundarySupplyTransition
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
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

open Theory.Compile

def histories (k : Nat) (cfg : Header n) (src : Row n) :=
  Formula.conj (.eq src.first (indices (pivotAt k cfg)))
    (.eq src.second (Travel.snoc src.first src.key))

def initialHistories (k : Nat) (rest : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    Proof Δ (histories k (header g) (here k (SourceBudget.leading rest) g .one)) := by
  let g := SourceBudget.input k p
  let driver := SourceBudget.leading rest
  let pol := compile k driver
  let b := (here k driver g .zero).board
  have seed := (zeroEq (Δ := Δ) k pol g).eqTrans (seedEq _ _ _)
  have pos := Ordinary.live (Proof.conjLeft (SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (Permanent.roof .zero))) :=
    SourceBudget.firstCommand rest _ _
  have out := (emitDraw k cmd).eqTrans (drawEq (Frame.paid pos) plan)
  have written := Generate.first ((nextEq (Δ := Δ) k pol g .zero).eqTrans (updateEq _ _ _ _))
    (leftField out) (leftField (rightField out))
  have key := (leftField (rightField (leftField written))).eqTrans
    (leftField (rightField (leftField seed)))
  have h1 := (leftField (leftField (rightField written))).eqTrans
    (leftField (leftField (rightField seed)))
  have h2 := (leftField (rightField (leftField (rightField written)))).eqTrans
    (leftField (rightField (leftField (rightField seed))))
  let cfg := header g
  have next := Series.next (Δ := Δ) k cfg.budget cfg.archive cfg.base cfg.height 2
  have hist := (mapOne Lists.indices next).eqTrans (Travel.Birth.rangeNext _)
  exact .conjIntro h1 (h2.eqTrans (hist.eqTrans (mapTwo Arithmetic.Program.Batch.extend
    (mapTwo .nodeCode key.symmEq (.refl _)) h1.symmEq)))

def topSite (k : Nat) (p : Term n) :
    Proof Δ (Placement.part (sourceTable (k+1) p) .zero
      (cutCell (asserted k) (Theory.Compile.base k) (SourceBudget.leftTree k p) (bookRoot k))) :=
  Placement.place (Placement.expand (Placement.start (SourceBudget.tree (k+1) p))
    (mapOne tableCode (SourceBudget.cutEq k p)))

def initial (k : Nat) (rest : Program 3) (p : Term n) :=
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (SourceBudget.leading rest) g .one
  let u := Prefix.Check.body (k+1) (page (k+1) cfg)
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let w := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  let table := sourceTable (k+1) p
  let l := SourceBudget.leftTree k p
  Formula.conj (recordAt cfg.budget table u j .zero (asserted k) l)
    (.conj (Denials.live cfg.budget (snapshot (k+1) row.log row.board)
      row.key row.marker j v w u pivot (asserted k))
    (.conj (Placement.part table (.binary skipLeft .zero l) (bookRoot k))
      (SourceBudget.split k rest p)))

def initialProof (rest : Program 3)
    (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (initial k rest p) := by
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  have split := SourceBudget.splitProof rest (refutationValid _ ok)
  have bounds := Proof.conjRight (.conjRight split)
  have grade := Proof.conjLeft bounds
  have paid := Proof.conjLeft (.conjRight (.conjRight bounds))
  have step := Proof.conjRight (SourceBudget.step (Δ := Δ) (k+1) rest p)
  have credit := (Proof.conjRight (.conjRight step)).eqTrans (SourceBudget.seedCredit _ _ _)
  have room := replaceBound credit (.refl _) grade
  have hist := initialHistories (Δ := Δ) (k+1) rest p
  have next := Series.next (Δ := Δ) (k+1) cfg.budget cfg.archive cfg.base cfg.height 2
  have children := Placement.cut (topSite (Δ := Δ) k p)
  exact .conjIntro (record children next room paid)
    (.conjIntro (liveAt (Opening.reserve (.conjLeft step)) (.conjLeft hist) (.conjRight hist) grade)
      (.conjIntro children.right split))

def initialInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute (k+1)) (.var 0)) .one)
      (initial k rest (.var 0)))) :=
  .allIntro (.impIntro (initialProof rest assumeEq))

end Birth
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
