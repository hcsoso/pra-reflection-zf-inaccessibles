import TimeTravelZF.BoundaryTableNestedSafe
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

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Transfer

namespace Dest
open Cert.Vault.Special.Mixed (item guarded selectLive selectZero extract)
variable {gate : Program 1}
open Depth.Ledger
open Support.Check (which)
open Support.Check.Scope (bodyOf argsOf selection)
variable {labels : Term n}

namespace Safe
def ordinary (old : Proof Δ (valid k N P b labels log)) (r : Term n)
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (valid k N P b labels (Travel.snoc log (Links.target t r))) :=
  .conjIntro (pushOrdinary (.conjLeft old) r nz)
    (SetLog.append (.conjRight old)
      (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq)))
      (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq))))

def service (old : Proof Δ (valid k N P b labels log))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (dest : Proof Δ (guarded Seal.Back.replayGate (Annotation.frame t) (Links.target t r)))
    (no : Proof Δ (SetLog.applies (Links.target t r)).neg) :
    Proof Δ (valid k N P b labels (Travel.snoc log (Links.target t r))) :=
  .conjIntro (pushService (.conjLeft old) zero dest) (SetLog.skip (.conjRight old) no)

def setService (old : Proof Δ (valid k N P b labels log))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (dest : Proof Δ (guarded Seal.Back.replayGate (Annotation.frame t) (Links.target t r)))
    (page : Proof Δ (Support.Check.condition N (fst (snapshot k P b))
      (Annotation.page t) (Annotation.left t) (Annotation.frame t)))
    (origin : Proof Δ (Support.Check.Origin.check N labels (sourceF r) (Annotation.left t)
      (Annotation.frame t) (Links.context r) (Annotation.deps t) (Links.notes r) (children r))) :
    Proof Δ (valid k N P b labels (Travel.snoc log (Links.target t r))) :=
  .conjIntro (pushService (.conjLeft old) zero dest) (SetLog.append (.conjRight old) page origin)

def cut (old : Proof Δ (valid k N P b labels log)) (pc w xs ann kids : Term n)
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    Proof Δ (valid k N P b labels (extendedLog k driver g i pc f l log w xs ctx ann kids)) := by
  let t := newNote k driver g i pc l w xs
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head frame
  refine ordinary old (reference log f ctx ann kids) (.impIntro ?_)
  exact .impElim (PRA.under _ (Cert.Vault.Special.checked proof))
    ((PRA.under _ eq.symmEq).eqTrans assumeEq)

def ready (k : Nat) (init : Program 1) (rest decide : Program 3) (p i labels log : Term n) :=
  reached k (compile k (compiled k init rest decide)) (SourceBudget.input k p) i labels log

def nextCut (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf labels : Term n) :=
  let d := compiled k init rest decide
  let g := SourceBudget.input k p
  let L := extendedLog k d g i pc (TreeScan.argument x) (lhs x) log w xs ctx .zero .zero
  Formula.conj (atRight k init (send k rest) (updateAt decide) scanner p i table pc x log w xs ctx cs shelf)
    (ready k init rest decide p (.unary .succ (.unary .succ i)) labels L)

def enter (old : Proof Δ (Transfer.pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (safe : Proof Δ (ready k init rest decide p i labels log))
    (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (nextCut k init rest decide scanner p i table pc x log w xs ctx cs shelf labels) := by
  have facts := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
  have done := enterRight old en
  have checked := Proof.conjLeft (Proof.conjLeft done)
  have last := advance (advance safe (Inputs.previous checked)) checked
  exact .conjIntro done (cut last _ _ _ _ _ (.conjLeft (.conjRight facts)))

def selected (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i log ctx cs f labels : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (compiled k init rest decide) g (.unary .succ i)
  let z := selectedKey ctx cs f
  Formula.conj (ready k init rest decide p (.unary .succ i) labels log)
    (classified (header g).budget (snapshot k row.log row.board) labels (note z) (refAt (fst z)))

def arrive (safe : Proof Δ (ready k init rest decide p i labels log))
    (done : Proof Δ (deliveredAt k init rest decide scanner p i table log ctx cs f shelf x)) :
    Proof Δ (selected k init rest decide p i log ctx cs f labels) := by
  have last := advance safe (Proof.conjLeft (Proof.conjLeft done))
  exact .conjIntro last (atDelivery (.conjLeft last) (.conjRight last) done)

open Theory.Compile.TowerReplay (rules)

def beginInPRA (rest decide : Program 3) : Proof (n := 0) []
    (.all (.all (.imp (.eq (.unary (Theory.refute 0) (.var 1)) .one)
      (.conj (Seed.opening 0 (send 0 rest) (updateAt decide) (rules 0) (.var 1))
        (ready 0 (Seed.initialCode 0) rest decide (.var 1) .zero (.var 0) .zero))))) :=
  .allIntro (.allIntro (.impIntro (.conjIntro
    (Thin.Books.beginZF _ _ assumeEq) (nil _ _ _ _ _))))

def enterInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
    .imp (Transfer.pendingAt k init rest decide scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1))
      (.imp (ready k init rest decide (.var 11) (.var 10) (.var 0) (.var 6))
      (.imp (TreeScan.enabled cutRule scanner (.var 7) (.var 3))
      (nextCut k init rest decide scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (enter (.logical (.premise (.succ ((.succ (.zero)))))) (.logical (.premise (.succ (.zero)))) (.logical (.premise .zero)))))

def arriveInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
    .imp (ready k init rest decide (.var 9) (.var 8) (.var 0) (.var 6))
      (.imp (deliveredAt k init rest decide scanner (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1))
      (selected k init rest decide (.var 9) (.var 8) (.var 6) (.var 5) (.var 4) (.var 3) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (arrive (.logical (.premise (.succ (.zero)))) (.logical (.premise .zero))))

end Safe

end Dest

end Transfer

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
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
