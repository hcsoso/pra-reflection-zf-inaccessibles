import TimeTravelZF.BoundarySupplySend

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


def headReceiver (old : Proof Δ (Context.checks N q s log w ctx xs (TreeScan.push receiver cs)))
    (atHead : Proof Δ (Travel.slot ctx .zero (tagTerm 8 f))) :
    Proof Δ (Context.usable N q s log w (tagTerm 8 f) (Env.get xs .zero) receiver) :=
  Context.take (Inputs.change (Inputs.value atHead) (.refl _) (Inputs.value (lookupFirst _ _))
    (Inputs.atRow old (Grid.inside atHead)))

def both (k : Nat) (policy : Program 3) (g i L w a b j z log receiver u l A B c C D : Term n) :=
  let cfg := header g
  let src := now k policy g i
  let dst := write k cfg src (Bank.base z) j
  let d := width k (debit src.board)
  Formula.conj (receipt k policy g i receiver u l A B c C D)
    (Delivery.returned cfg.budget (snd (snd g)) (snapshot k dst.log dst.board) log
      (Prefix.tags L j) receiver (Bank.argument d j z) (Bank.bodyTree w a b d j z))

def combine (h : Proof Δ (result k policy g i L w a b j z log))
    (rows : let src := now k policy g i
            Proof Δ (Context.checks (header g).budget (snd (snd g))
              (snapshot k src.log src.board) log w ctx xs (TreeScan.push receiver cs)))
    (atHead : Proof Δ (Travel.slot ctx .zero (Delivery.denial a b)))
    (reg : let src := now k policy g i
           Proof Δ (registered k (header g).budget src.log src.board receiver u l A B c C D)) :
    Proof Δ (both k policy g i L w a b j z log receiver u l A B c C D) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have tree := Proof.conjRight data
  have post := Preserve.draw (header g).budget j (Proof.conjLeft data) rows
  have first := headReceiver (f := Row.supply a b) rows atHead
  have last := headReceiver (f := Row.supply a b) post atHead
  exact .conjIntro (selected h first reg)
    (Delivery.send (.conjLeft tree) last (.conjRight tree))

def finish (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (p log cs u l A B c C D index : Term n) :=
  let pol := run k term Γ env denial tail readTree gradeAt
  let g := SourceBudget.input k p
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let H := Term.unary gradeAt g
  let N := (header g).budget
  let bank := bankToken pc xs 0
  Formula.imp (Context.checks N (snd (snd g)) (snapshot k src.log src.board) log w
      (TreeScan.ctx pc) xs (TreeScan.push receiver cs))
    (.imp (registered k N src.log src.board receiver u l A B c C D)
      (.conj (both k pol g .one (pad labels 5) w .zero (val (num term)) (Truth.value w term)
        bank log receiver u l A B c C D)
        (.imp (Internal.lower (Funding.required (source receiver)) (.unary .succ H))
          (.imp (Internal.lower (now k pol g two).grade H)
            (.conj (Inputs.passes (check k pol) three g)
              (.conj ((reduction k pol (SourceBudget.fuel k)).legalAt p (amount three))
                (.conj (done k (header g) (now k pol g two) (now k pol g three))
                  (Paste.handoff k pol g .one (pad labels 5) w .zero bank log u index
                    receiver l A B c C D term))))))))

def prove (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (p log cs u l A B c C D index : Term n) :
    Proof Δ (finish k term Γ env denial tail readTree gradeAt p log cs u l A B c C D index) := by
  let pol := run k term Γ env denial tail readTree gradeAt
  let g := SourceBudget.input k p
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let N := (header g).budget
  let P := Context.checks N (snd (snd g)) (snapshot k src.log src.board) log w
    (TreeScan.ctx pc) xs (TreeScan.push receiver cs)
  let Q := registered k N src.log src.board receiver u l A B c C D
  let R := Internal.lower (Funding.required (source receiver)) (.unary .succ (.unary gradeAt g))
  let S := Internal.lower (now k pol g two).grade (.unary gradeAt g)
  have init := ready (Δ := Q :: P :: Δ) k term Γ env denial tail readTree gradeAt p
  have step := play log init
  have res := Proof.conjRight (Proof.conjRight step)
  have rows : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have link : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have out := combine res rows (Delivery.denialSlot (opened term Γ v g)) link
  have seen := Paste.atOpening index init step (Proof.conjLeft out)
    (second k term Γ env denial tail readTree gradeAt g)
  have supplied := Paste.opening init step seen
  have ticket := PRA.under S (PRA.under R (Proof.conjLeft out))
  have guard := permit ticket (second k term Γ env denial tail readTree gradeAt g)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have tests := (Inputs.yes (give guard)).eqTrans (PRA.under S (PRA.under R (Proof.conjLeft step)))
  have active := Proof.conjLeft (Proof.conjLeft (Proof.conjRight res))
  have moved := advanceSafe (PRA.under S (PRA.under R active)) guard
  exact .impIntro (.impIntro (.conjIntro out (.impIntro (.impIntro
    (.conjIntro tests (.conjIntro (legalFrom (atRoot tests))
      (.conjIntro moved (PRA.under S (PRA.under R supplied)))))))))

def finishInPRA (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (finish k term Γ env denial tail readTree gradeAt
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (
    .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (prove k term Γ env denial tail readTree gradeAt
    (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))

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
