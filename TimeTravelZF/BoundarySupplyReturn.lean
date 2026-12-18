import TimeTravelZF.BoundarySupplyContext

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

namespace Delivery
open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (pointer sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt)
open Annotation (origin)
variable {log ctx cs : Term n}

/-- The argument is copied into the environment and source formula selected
by the receiver's own pointer. The two local checks do not use color. -/
def returned (N p s log L c x t : Term n) :=
  let ptr := Cert.pointer c
  let dest := noteAt ptr
  let next := Mixed.boardFor s dest
  let out := Term.binary Path.Copy.applyCode c t
  Formula.conj (Context.usable N p next log (Context.resume dest)
    (sourceF (refAt ptr)) (sent (Annotation.origin dest) x) out)
    (.conj (Inspect.ok next out)
      (.conj (Color.Checked.state next)
          (.conj (Ledger.TreeCheck.ok L next out) (Ledger.Seal.Geometry.ok L next out))))

def copyReply (board : Proof Δ (Color.Checked.state s))
    (receiver : Proof Δ (Context.usable N p s log w (tagTerm 8 f) q c))
    (argument : Proof Δ (Context.usable N p s log w f x t))
    (seen : Proof Δ (Ledger.TreeCheck.ok L s t)) (safe : Proof Δ (Inspect.ok s t))
    (graph : Proof Δ (Ledger.Seal.Geometry.ok L s t)) :
    Proof Δ (returned N p s log L c x t) := by
  have used := Context.applyAt receiver argument
  have inspected := Inspect.applyAt receiver argument safe
  have dest := Path.LedgerCopy.nextBoard (Context.call receiver) board
  have facts := Ledger.TreeCheck.applyAt receiver argument board seen
  have geometry := Path.GeometryCopy.applyAt receiver argument board seen safe graph
  exact .conjIntro used (.conjIntro inspected (.conjIntro dest (.conjIntro facts geometry)))

def denial (a b : Term n) := tagTerm 8 (Row.supply a b)

def send (board : Proof Δ (Color.Checked.state s))
    (receiver : Proof Δ (Context.usable N p s log w (denial a b) q c))
    (h : Proof Δ (reply N p s log L w a b d j z)) :
    Proof Δ (returned N p s log L c (Bank.argument d j z) (Bank.bodyTree w a b d j z)) :=
  copyReply (f := Row.supply a b) board receiver (.conjLeft h) (.conjLeft (.conjRight h))
    (.conjLeft (.conjRight (.conjRight h))) (.conjRight (.conjRight (.conjRight h)))

def continueAt (k : Nat) (policy : Program 3) (g i L w a b j z log ctx xs cs : Term n) :=
  let cfg := header g
  let src := now k policy g i
  let dst := write k cfg src (Bank.base z) j
  let s := snapshot k dst.log dst.board
  let d := width k (debit src.board)
  let p := snd (snd g)
  let f := denial a b
  Formula.imp (Context.checks cfg.budget p (snapshot k src.log src.board) log w ctx xs cs)
    (.imp (mem ctx f) (returned cfg.budget p s log (Prefix.tags L j) (pick ctx cs f)
      (Bank.argument d j z) (Bank.bodyTree w a b d j z)))

def invoke (ctx xs cs : Term n) (h : Proof Δ (result k policy g i L w a b j z log)) :
    Proof Δ (continueAt k policy g i L w a b j z log ctx xs cs) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have tree := Proof.conjRight data
  refine .impIntro (.impIntro (send (q := pick ctx xs (denial a b))
    (PRA.under _ (PRA.under _ (Proof.conjLeft tree))) ?_
    (PRA.under _ (PRA.under _ (Proof.conjRight tree)))))
  exact Context.select (Preserve.draw (header g).budget j
    (PRA.under _ (PRA.under _ (Proof.conjLeft data))) (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero))

def denialSlot (atPC : Proof Δ (.eq pc (code (site 0 term depth nums (Leaf.context term Γ))))) :
    Proof Δ (Travel.slot (TreeScan.ctx pc) .zero (denial .zero (val (num term)))) := by
  have one : Library.Encode.Builds Δ (Source.Quote.lit 1) (.binary .add .zero .one) :=
    (numeralEquation Library.Encode.args 1).eqTrans (zeroAdd .one).symmEq
  have left := Library.Encode.tag 1 (Library.Encode.join Library.Encode.zero one)
  have right := Library.Encode.tag 5 (Library.Encode.join (Library.Encode.ident (num term))
    (Library.Encode.zero (Δ := Δ)))
  have head := Library.Encode.tag 8 (Library.Encode.tag 10
    (Library.Encode.tag 9 (Library.Encode.join left right)))
  have ctxEq := (TreeScan.ctxMap atPC).eqTrans
    ((Stock.addressContext (.bankSupply 0 term) (Leaf.context term Γ) .zero .zero).eqTrans
      (Library.Encode.cons head (Library.Encode.ident (Source.Quote.contextP (.bank 0 :: Γ)))))
  exact (mapTwo Lists.lookup ctxEq (.refl _)).eqTrans (lookupFirst _ _)

def denialHit (atPC : Proof Δ (.eq pc (code (site 0 term depth nums (Leaf.context term Γ))))) :
    Proof Δ (mem (TreeScan.ctx pc) (denial .zero (val (num term)))) :=
  Color.slotMem (denialSlot atPC)

def atCutLeaf (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx)
    (env denialValue tail fallback : Program 3) (log p cs : Term n) :=
  let pc := Leaf.address term Γ
  let ec := Leaf.environment k env
  let vc := Leaf.entries k denialValue tail
  let g := SourceBudget.input k p
  let v := cutReg k pc ec vc fallback p
  let w := Term.ternary ec .one v g
  let current := Term.ternary pc .one v g
  let xs := Term.ternary vc .one v g
  let token := bankToken current xs 0
  let pol := dispatchAt k pc ec vc fallback
  let src := now k pol g .one
  let cfg := header g
  let j := Truth.value w term
  let dst := write k cfg src (Bank.base token) j
  let s := snapshot k dst.log dst.board
  let d := width k (debit src.board)
  let ctx := TreeScan.ctx current
  let f := val (num term)
  Formula.conj (played log k pc ec vc fallback p 0 term)
    (.imp (Context.checks cfg.budget (snd (snd g)) (snapshot k src.log src.board) log w ctx xs cs)
      (returned cfg.budget (snd (snd g)) s log (Prefix.tags (pad labels 5) j)
        (pick ctx cs (denial .zero f)) (Bank.argument d j token)
        (Bank.bodyTree w .zero f d j token)))

def returnInPRA (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx)
    (env denialValue tail fallback : Program 3) : Proof (n := 0) []
    (.all (.all (.all (atCutLeaf k term Γ env denialValue tail fallback (.var 2) (.var 1) (.var 0))))) := by
  have init := Leaf.ready (n := 3) (Δ := []) k 1 (Aux.width term) term Γ
    env denialValue tail fallback (.var 1)
  have step := play (.var 2) init
  have hit := denialHit (term := term) (Γ := Γ) (depth := 1) (nums := Aux.width term)
    (Proof.conjLeft init)
  let g := SourceBudget.input k (.var 1 : Term 3)
  let vc := Leaf.entries k denialValue tail
  let pc := Leaf.address term Γ
  let v := cutReg k pc (Leaf.environment k env) vc fallback (.var 1 : Term 3)
  have ret := invoke (TreeScan.ctx (.ternary pc .one v g)) (.ternary vc .one v g) (.var 0)
    (Proof.conjRight (Proof.conjRight step))
  exact .allIntro (.allIntro (.allIntro (.conjIntro step (.impIntro
    (.impElim (.impElim (PRA.under _ ret) (.logical (.premise .zero))) (PRA.under _ hit))))))

end Delivery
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
