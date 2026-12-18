import TimeTravelZF.BoundaryTableNestedRegister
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
open Support.Check.Origin (leftHole rightHole)

def inserted (k : Nat) (policy : Program 3) (g i p b table log pc labels w c : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  Formula.conj (TableCopy.result k policy g (.unary .succ i) p b table log pc labels w c src)
    (.conj (.eq (size (labelsAfter labels w c)) (size dst.log))
      (valid k (header g).budget dst.log dst.board (labelsAfter labels w c)
        (finalLog k policy g i log pc w c src)))

def insert (table pc : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) (Batch.Mixed.now k policy g i) x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (fuel : Proof Δ (Internal.lower (Frame.fuel (Batch.Mixed.now k policy g i).board) (.numeral 3)))
    (scope : Proof Δ (Support.Check.Scope.oneArg (width k (Batch.Mixed.now k policy g i).board) (Env.obj w) c))
    (paid : Proof Δ (prices (header g).budget c))
    (sync : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy g i).log)))
    (old : Proof Δ (valid k (header g).budget (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)) :
    Proof Δ (inserted k policy g i p b table log pc labels w c) := by
  let src := Batch.Mixed.now k policy g i
  have data := Proof.impElim (syncAfter table log pc labels step post
    (.conjIntro (.conjLeft scope) paid)) sync
  have facts := Proof.conjLeft (Proof.conjLeft data)
  have left := Proof.conjLeft post
  have right := Proof.conjLeft (Proof.conjRight post)
  have back := Proof.conjRight (Proof.conjRight post)
  have pos := Frame.debitWidth (Δ := Δ) k src.board
  have mem₁ := Pages.fromDraw step fuel
  have mem₂ := Pages.keep left mem₁
  have hit₁ := Support.Check.left (Pages.demand mem₁ w c 3 pos) (Support.Check.savedTag _ _ _ _ _)
  have hit₂ := Support.Check.right (Pages.demand mem₂ w c 4 pos) (Support.Check.savedTag _ _ _ _ _)
  have first := register (src₀ := Batch.Mixed.now k policy g (.unary .succ i)) pc (leftHole c)
    (triple step (grow w c old)) hit₁ (.conjLeft facts)
    (Support.Check.Scope.build w (size src.log) 3 (Support.Check.Scope.leftForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  have second := register (src₀ := Batch.Mixed.now k policy g (Ordinary.bump 2 i)) pc (rightHole c)
    (pairStep left first) hit₂ (.conjRight facts)
    (Support.Check.Scope.build w (size src.log) 4 (Support.Check.Scope.rightForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  exact .conjIntro (.conjLeft data) (.conjIntro (.conjRight data) (returnStep back (pairStep right second)))

def insertionLaw (k : Nat) (policy driver : Program 3) (a i x p b table log pc labels w c : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  Formula.imp (Batch.Mixed.inputsAt k policy g i x p b)
    (.imp (Batch.Mixed.commandsAt k policy driver g i x p b)
    (.imp (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c)
    (.imp (prices (header g).budget c)
    (.imp (.eq (size labels) (size src.log))
    (.imp (valid k (header g).budget (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board labels log)
      (inserted k policy g i p b table log pc labels w c))))))

def insertionProof (k : Nat) (policy driver : Program 3) (a i x p b table log pc labels w c : Term n) :
    Proof Δ (insertionLaw k policy driver a i x p b table log pc labels w c) := by
  let g := SourceBudget.input k a
  let args := Batch.Mixed.inputsAt k policy g i x p b
  let cmd := Batch.Mixed.commandsAt k policy driver g i x p b
  have old : Proof (cmd :: args :: Δ) args := .logical (.premise (.succ .zero))
  have req : Proof (cmd :: args :: Δ) cmd := .logical (.premise .zero)
  have run := Batch.Mixed.repeatAt old req (Batch.Mixed.sourceFloor k a)
  have step := Batch.Mixed.insertStep (.conjLeft old) (.conjLeft req) (.conjLeft (.conjRight old))
  have last := Proof.conjRight run
  have post : Proof (cmd :: args :: Δ) (Batch.Mixed.post k policy g i p b) :=
    .conjIntro (.conjLeft run) (.conjIntro (.conjLeft last) (.conjLeft (.conjRight last)))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact insert table pc
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.conjRight step)))))
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ post))))
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.conjLeft (.conjRight (.conjRight old)))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def insertionInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (insertionLaw k policy driver (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact insertionProof k policy driver _ _ _ _ _ _ _ _ _ _ _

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
