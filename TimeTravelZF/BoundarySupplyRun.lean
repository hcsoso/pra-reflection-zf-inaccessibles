import TimeTravelZF.BoundarySupplyArchive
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

def dispatch (atPC : Proof Δ (.eq (.ternary PC i v g) (code (site idx term depth nums Γ))))
    (EnvCode Values fallback : Program 3) :
    let pc := Term.ternary PC i v g
    let w := Term.ternary EnvCode i v g
    let xs := Term.ternary Values i v g
    let entry := Bank.tokenAt (TreeScan.ctx pc) xs (.numeral idx)
    Proof Δ (.eq (.ternary (route PC EnvCode Values fallback) i v g)
      (request (Bank.base entry) (Truth.value w term))) := by
  have base := Ledger.headEqOf (Ledger.tailEqOf (readToken (.ternary Values i v g) atPC))
  exact (emit atPC EnvCode Values fallback).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode base (readValue _ atPC)))

def pre (k : Nat) (src : Row n) (L w a z W r h t c f U : Term n) :=
  let b := debit src.board
  Formula.conj (allowed k src (Bank.base z))
    (.conj (aligned L src.log)
    (.conj (inBoard k b (Bank.owner z))
    (.conj (ceiling k b (Bank.base z) W r)
      (Prefix.link k src.log b L W (Ledger.Facts.pt w a)
        (dot h .zero t c f) t Ledger.bank U))))

def result (k : Nat) (policy : Program 3) (g i L w a b j z log : Term n) :=
  let cfg := header g
  let src := now k policy g i
  let dst := write k cfg src (Bank.base z) j
  let next := now k policy g (.unary .succ i)
  let labels := Prefix.tags L j
  Formula.conj (enabled k policy g i)
    (.conj (done k cfg src next)
    (.conj (matchesRow next dst)
    (.conj (aligned labels next.log)
      (.conj (inBoard k src.board (Bank.base z))
      (.conj (Color.Checked.state (snapshot k dst.log dst.board))
      (reply cfg.budget (snd (snd g)) (snapshot k dst.log dst.board) log labels
        w a b (width k (debit src.board)) j z))))))

def execute {term : Aux.Num} (log : Term n) (old : Proof Δ (active k policy g i))
    (cmd : Proof Δ (.eq (action k policy g i) (request (Bank.base z) (Truth.value w term))))
    (valid : Proof Δ (pre k (now k policy g i) L w a z W r h t c f U)) :
    Proof Δ (result k policy g i L w a (val (num term)) (Truth.value w term) z log) := by
  let src := now k policy g i
  let M := (header g).budget
  let j := Truth.value w term
  have ok := Proof.conjLeft valid
  have hx := chargedLive (Proof.conjRight ok)
  have al := Proof.conjLeft (Proof.conjRight valid)
  have data := Proof.conjRight (Proof.conjRight valid)
  have guard : Proof Δ (enabled k policy g i) := rowOK cmd ok (fst g) _ rfl
  have eq := (succEq k policy g i).eqTrans (rowEq cmd _ _ _)
  have rows := decodeEq eq
  have labels := Prefix.matchesAt M j hx al
  have tree := issued (term := term) M (snd (snd g)) M log hx al
    (Proof.conjLeft data) (Proof.conjLeft (Proof.conjRight data)) (Proof.conjRight (Proof.conjRight data))
  have color := Projection.checked M j hx al (Prefix.Check.debitState (Proof.conjRight old))
  exact .conjIntro guard (.conjIntro (advanceSafe old guard) (.conjIntro rows
    (.conjIntro (BankSeed.rewrite (.conjLeft rows) labels)
      (.conjIntro (.conjRight ok) (.conjIntro color tree)))))

def branch (k : Nat) (PC EnvCode Values fallback : Program 3) (g i : Term n) :=
  reg k (route PC EnvCode Values fallback) g i

def bankToken (pc xs : Term n) (idx : Nat) :=
  Bank.tokenAt (TreeScan.ctx pc) xs (.numeral idx)

def atSite {term : Aux.Num} (log : Term n)
    (atPC : Proof Δ (.eq (.ternary PC i (branch k PC EnvCode Values fallback g i) g)
      (code (site idx term depth nums Γ))))
    (old : Proof Δ (active k (route PC EnvCode Values fallback) g i))
    (valid :
      let v := branch k PC EnvCode Values fallback g i
      let entry := bankToken (.ternary PC i v g) (.ternary Values i v g) idx
      Proof Δ (pre k (decode v) L (.ternary EnvCode i v g) (.numeral idx) entry W r h t c f U)) :
    let v := branch k PC EnvCode Values fallback g i
    let entry := bankToken (.ternary PC i v g) (.ternary Values i v g) idx
    let w := Term.ternary EnvCode i v g
    Proof Δ (result k (route PC EnvCode Values fallback) g i L w (.numeral idx)
      (val (num term)) (Truth.value w term) entry log) :=
  execute log old (dispatch atPC EnvCode Values fallback) valid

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
