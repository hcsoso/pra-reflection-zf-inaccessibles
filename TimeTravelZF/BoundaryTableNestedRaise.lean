import TimeTravelZF.BoundaryTableNestedBinding
import TimeTravelZF.BoundaryTableNestedUnpack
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

namespace Thin

namespace Raise
open Depth.Ledger.DynamicRows (cells)
open Cert.Retype (atPosition)
open Path.Retain.Rows (arg)
open Reindex

/-- Each row retains its own proof occurrence even if several formulas coincide. -/
def cell (j _w a ctx xs cs : Term n) :=
  let c := Env.get cs j
  Path.Retain.liftTree (Env.get ctx j) (owner c) a (Env.get xs j) c

def body : Term 6 := cell (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def values (j y a ctx xs cs : Term n) : Fin 6 → Term n :=
  Fin.cases j (Fin.cases y (Fin.cases a (Fin.cases ctx (Fin.cases xs (Fin.cases cs Fin.elim0)))))

def selectors : Arguments 2 6 :=
  let l := fun x : Program 2 => leftCode.apply₁ x
  let r := fun x : Program 2 => rightCode.apply₁ x
  let q : Program 2 := .proj 1
  .cons (.proj 0) (.cons (l (l q)) (.cons (r (l q)) (.cons (l (r q))
    (.cons (l (r (r q))) (.cons (r (r (r q))) .nil)))))

def program : Program 2 := .comp (Test.term body) selectors

set_option maxHeartbeats 1200000 in
theorem inst (j y a ctx xs cs : Term n) :
    body.subst (values j y a ctx xs cs) = cell j y a ctx xs cs := by
  simp only [body,cell,Path.Retain.liftTree,Path.Retain.rebuild,Path.run,Path.runAt,Path.addr,Path.radius,Travel.plus,Path.limit,Path.pack,pair,
    Env.extended,owner,Cert.details,fst,snd,hd,Env.get,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst]
  rfl

def equation (j y a ctx xs cs : Term n) :
    Proof Δ (.eq (.binary program j (arg y a ctx xs cs)) (cell j y a ctx xs cs)) := by
  have p := Test.termEq (Δ := Δ) (values j y a ctx xs cs) body
  rw [inst] at p
  let ts := Path.binaryArgs j (arg y a ctx xs cs)
  have q : Proof Δ (.eq (.app (.proj 1) ts) (arg y a ctx xs cs)) := .equation (.proj 1 ts)
  refine Proof.eqTrans ?_ p
  refine Proof.replaceArgs (f := Test.term body) (xs := argumentTerms ts selectors)
    (.equation (.comp _ _ _)) ?_
  exact consEq (.equation (.proj 0 ts)) (consEq (Path.Copy.L (Path.Copy.L q)) (consEq (Path.Copy.R (Path.Copy.L q))
    (consEq (Path.Copy.L (Path.Copy.R q)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R q)))
      (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R q))) (fun i => Fin.elim0 i))))))


def row (a : Term n) (old : Proof Δ (Shelf.entry k N table p b log bound w
    (Env.get ctx j) (Env.get xs j) (Env.get cs j))) :
    Proof Δ (Shelf.entry k N table p b log bound (Env.extended false w a)
      (.unary Commute.targetLift (Env.get ctx j)) (Env.get xs j) (.binary program j (arg w a ctx xs cs))) :=
  attach (Path.Retain.PhysicalReturn.extendSame false a (.conjRight old))
    (Parametric.changeCert (equation _ _ _ _ _ _) (Path.Retain.Binding.liftValid a (.conjLeft old)))

def tailTrees (w a ctx xs cs : Term n) := cells program (arg w a ctx xs cs) ctx

def liftContext (a : Term n) (old : Proof Δ (valid k N table p b log bound w ctx xs cs)) :
    Proof Δ (valid k N table p b log bound (Env.extended false w a)
      (imageOf Commute.targetLift ctx) xs (tailTrees w a ctx xs cs)) := by
  refine Inputs.build ((Proof.conjLeft old).eqTrans (Cert.Retype.length _ _).symmEq)
    (Depth.Ledger.DynamicRows.length _ _ _) (.impIntro ?_)
  let h := imageOf Commute.targetLift ctx
  let test := Parametric.Checked.test (Nested.test k)
  let base := ProofTree.Context.base N (Nested.world table p b) (snapshot k p b)
    (pair log bound) (Env.extended false w a)
  let pos := Inputs.witness (Inputs.inspect test) (size h) (Inputs.bundle base h xs (tailTrees w a ctx xs cs))
  let P := inRange h pos
  have live := Cert.Retype.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
  have prior := Parametric.Checked.take (Inputs.atRow (PRA.under P old) live)
  exact Inputs.change (atPosition _ live).symmEq (.refl _)
    (Depth.Ledger.DynamicRows.read program (arg w a ctx xs cs) live).symmEq
    (Parametric.Checked.give (row a prior))

def witness (ctx xs d : Term n) := Inputs.pick ctx xs (tagTerm 10 d)

def opened (k : Nat) (N table p b log bound w ctx xs cs d : Term n) :=
  let x := witness ctx xs d
  let c := witness ctx cs d
  Formula.conj (inBoard k b (lhs x))
    (valid k N table p b log bound (Env.extended false w (lhs x))
      (TreeScan.push d (imageOf Commute.targetLift ctx)) (TreeScan.push (rhs x) xs)
      (TreeScan.push (lhs c) (tailTrees w (lhs x) ctx xs cs)))

def openWitness (old : Proof Δ (valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    Proof Δ (opened k N table p b log bound w ctx xs cs d) := by
  have e := Shelf.select old hit
  have sub := Proof.conjRight (Parametric.object (Proof.conjLeft e))
  have live := Proof.conjLeft (Proof.conjLeft sub)
  exact .conjIntro (replaceBound (Prefix.Check.countEq _ _ _) (.refl _) live)
    (add (liftContext _ old)
      (attach (Path.Retain.PhysicalReturn.extendSame false _ (.conjRight e)) (.conjRight sub)))

def witnessInPRA (k : Nat) : Proof (n := 0) [] (
      (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp (valid k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1))
      (.imp (mem (.var 3) (tagTerm 10 (.var 0)))
      (opened k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (openWitness (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Raise

end Thin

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
