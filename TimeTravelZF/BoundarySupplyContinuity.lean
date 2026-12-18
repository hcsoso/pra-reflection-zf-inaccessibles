import TimeTravelZF.BoundarySupplyIssue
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

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

variable {dst : Term n}

def preserve (link : Inputs.Archive.Link N s dst) (D : Track.Batch.Directed s dst)
    (old : Proof Δ (holds N table s log f x t r w m)) :
    Proof Δ (holds N table dst log f x t r w m) := by
  have tick := Proof.conjLeft old
  have val := Proof.conjRight tick
  have tail := Proof.conjRight old
  have src := Proof.conjRight tail
  have frame := Proof.conjRight src
  exact .conjIntro (.conjIntro (.conjLeft tick) (.conjIntro (.conjLeft val)
    (link (.conjRight val)))) (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft src)
      (.conjIntro (.conjLeft frame) (D.ready (.conjRight frame)))))

def change (eq : Proof Δ (.eq dst s)) (old : Proof Δ (holds N table s log f x t r w m)) :
    Proof Δ (holds N table dst log f x t r w m) := by
  have tick := Proof.conjLeft old
  have val := Proof.conjRight tick
  have tail := Proof.conjRight old
  have src := Proof.conjRight tail
  have frame := Proof.conjRight src
  have ready := Proof.conjRight frame
  have rows := Proof.conjLeft ready
  have pending := Proof.conjLeft rows
  refine .conjIntro (.conjIntro (.conjLeft tick) ?_) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjLeft src) (.conjIntro (.conjLeft frame)
      (.conjIntro (.conjIntro ?_ (.conjRight rows)) (.conjRight ready)))))
  · rw [← unfoldItems] at val ⊢
    refine Annotation.transport schemaFree ?_ val
    exact Annotation.consEq (.refl _) (Annotation.consEq (.refl _)
      (Annotation.consEq eq.symmEq (fun _ => .refl _)))
  · exact .conjIntro (.conjLeft pending) (.conjIntro (.conjLeft (.conjRight pending))
      ((mapTwo (Inputs.check (Inputs.inspect (Rows.test true))) (.refl _)
        (mapTwo .pairCode (mapTwo .pairCode eq (.refl _)) (.refl _))).eqTrans
          (.conjRight (.conjRight pending))))

def pay (old : Proof Δ (holds N table (snapshot k p b) log f x t r w m)) :
    Proof Δ (holds N table (snapshot k p (debit b)) log f x t r w m) :=
  preserve (Preserve.debitLink _ _ _ _) (Preserve.debitDirected _ _ _) old

def birth (M c i flag e : Term n)
    (old : Proof Δ (holds N table (snapshot k p b) log f x t r w m)) :
    Proof Δ (holds N table (Preserve.current k M p b c i flag e) log f x t r w m) :=
  preserve (Preserve.keepLive _ _ _ _ _ _ _ _ _) (Preserve.directed _ _ _ _ _ _ _ _) old

def series (a : Term n) (len : Nat)
    (old : Proof Δ (holds N table (snapshot k p b) log f x t r w m)) :
    Proof Δ (holds N table (snapshot k (Series.logAt k N p b a len) (Series.body k N p b a len))
      log f x t r w m) := by
  induction len with
  | zero => exact old
  | succ h ih =>
    exact birth N (Series.flag h) a .one
      (.binary (Machine.upperEdges k) (Series.body k N p b a h) a) ih

def atStep (k : Nat) (driver : Program 3) (g i table log f x t r w m : Term n) :=
  let row := here k driver g i
  holds (header g).budget table (snapshot k row.log row.board) log f x t r w m

def pairStep (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (step : Proof Δ (ChoiceBatch.switched k driver g i a)) :
    Proof Δ (atStep k driver g (.unary .succ i) table log f x t r w m) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact change (Paste.viewEq k (.conjLeft next) (.conjRight next)) (series a 2 (pay old))

def drawStep (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h)) :
    Proof Δ (atStep k driver g (.unary .succ i) table log f x t r w m) := by
  let b := (here k driver g i).board
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now cmd (Frame.paid (Ordinary.live ok)) plan
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact change (Paste.viewEq k (.conjLeft next) (.conjRight next))
    (birth (header g).budget .zero .zero .one (.binary (Machine.upperEdges k) (debit b) .zero) (pay old))

/-- A cut extends the checked prefix and keeps an arbitrary older
ordinary call, including repeated object slots and its original log. -/
def acrossCut (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F ctx l R))) :
    let j := Term.unary .succ (.unary .succ i)
    Proof Δ (.conj (Inputs.passes (checkCode k (compile k driver)) j g)
      (.conj (atCut k driver g i table pc F l R) (atStep k driver g j table log f x t r w m))) := by
  have done := ChoiceBatch.prepare now tick choose (.refl _) funds
  have reg := Proof.conjLeft (.conjRight done)
  exact .conjIntro (ChoiceBatch.extend checked done) (.conjIntro (fromPrepared site done)
    (pairStep (drawStep old now tick (.conjLeft funds)) (.conjLeft reg)))

end OrdinaryCall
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
