import TimeTravelZF.BoundarySupplyReserve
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

def accepted (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree : Program 1) (p log cs : Term n) :=
  let pol := run k term Γ env denial tail readTree (gradeFor readTree)
  let g := SourceBudget.input k p
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let cfg := header g
  let bank := bankToken pc xs 0
  let r := Paste.Route.bankIndex (source receiver)
  let e := Paste.Route.expression (source receiver)
  Formula.imp (Context.checks cfg.budget (snd (snd g)) (snapshot k src.log src.board) log w
      (TreeScan.ctx pc) xs (TreeScan.push receiver cs))
    (.imp (pointsToReserve k cfg src receiver)
      (.conj ((reduction k pol (SourceBudget.fuel k)).legalAt p (amount three))
        (Paste.receivedAt k pol g .one (pad labels 5) w bank log (page k cfg) receiver r term e
          (Paste.rowLevel (Paste.resumed receiver) e))))

def accept (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree : Program 1) (p log cs : Term n) :
    Proof Δ (accepted k term Γ env denial tail readTree p log cs) := by
  let gradeAt := gradeFor readTree
  let pol := run k term Γ env denial tail readTree gradeAt
  let next := route (once term Γ) (Leaf.environment k env) (Leaf.entries k denial tail)
    (resumeCode k readTree gradeAt)
  let g := SourceBudget.input k p
  let cfg := header g
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let P := Context.checks cfg.budget (snd (snd g)) (snapshot k src.log src.board) log w
    (TreeScan.ctx pc) xs (TreeScan.push receiver cs)
  let Q := pointsToReserve k cfg src receiver
  let Θ := Q :: P :: Δ
  have rows : Proof Θ P := .logical (.premise (.succ .zero))
  have address : Proof Θ Q := .logical (.premise .zero)
  have init := advanceSafe (beginSafe k (start k next) _ _) (readyFirst (Δ := Θ) k next p)
  have link := register (Proof.conjLeft (Proof.conjLeft init)) address
  have use := headReceiver (f := Row.supply .zero (val (num term))) rows
    (Delivery.denialSlot (opened term Γ v g))
  have credit := funded use link
  have step := play log (ready (Δ := Θ) k term Γ env denial tail readTree gradeAt p)
  have bounds := paid readTree (Proof.conjRight (Proof.conjRight step)) credit (initialGrade k next p)
  have rule := automaticProof (Δ := Θ) k term Γ env denial tail readTree gradeAt p log cs
    (page k cfg) cfg.height (stampAt k cfg 2) (stampAt k cfg 3) src.amount src.first src.second
  exact .impIntro (.impIntro (.impElim (.impElim (.impElim (.impElim rule rows) link)
    (.conjLeft bounds)) (.conjRight bounds)))

def acceptedInPRA (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree : Program 1) : Proof (n := 0) []
    (.all (.all (.all (accepted k term Γ env denial tail readTree (.var 2) (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.allIntro (accept k term Γ env denial tail readTree (.var 2) (.var 1) (.var 0))))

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
