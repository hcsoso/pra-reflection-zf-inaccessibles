import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCarryStep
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

namespace Carry
open Prefix.Check (paged)
open Ledger.Facts (pt)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
open Depth.Ledger
open Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

def advance (ih : Proof Δ (below k L N table p b log bound v (Travel.fields a d pivot h z) i)) :
    Proof Δ (below k L N table p b log bound v (Travel.fields a d pivot h z) (.unary .succ i)) := by
  let q := Travel.fields a d pivot h z
  let P := archived k N table p b log bound (owner i) (form i) (proofAt i) i
  let Q := scope (owner i) (form i)
  let R := Head.guards L (snapshot k p b) i
  have lawAt : Proof Δ (law k L N table p b log bound v q i) :=
    .impIntro (.impIntro (.impIntro (advanceTree (PRA.under R (PRA.under Q (PRA.under P ih)))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))
  rw [← inst] at lawAt
  exact (Inputs.yes ((checkEq _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give lawAt))).eqTrans ih

def all (k : Nat) (L N table p b log bound v a d pivot h z i : Term n) :
    Proof Δ (below k L N table p b log bound v (Travel.fields a d pivot h z) i) := by
  let e := params L N table p b log bound v (Travel.fields a d pivot h z)
  let A := Inputs.passes (check k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (check k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise L) (rise N) (rise table) (rise p) (rise b) (rise log) (rise bound)
          (rise v) (Travel.fields (rise a) (rise d) (rise pivot) (rise h) (rise z)) := by
        simp only [e,params,ProofTree.config,Travel.fields,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def copy (v a d pivot h z : Term n)
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (fit : Proof Δ (scope y f)) (ok : Proof Δ (Head.guards L (snapshot k p b) c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (Head.guards L (snapshot k p (Merge.output k v b q)) (run k v q c)) :=
  earlier (all k L N table p b log bound v a d pivot h z (.unary .succ c)) (withinSelf _) old fit ok

def copyLaw (k : Nat) (L N table p b log bound v a d pivot h z y f x c : Term n) :=
  let q := Travel.fields a d pivot h z
  Formula.imp (archived k N table p b log bound y f x c)
    (.imp (scope y f) (.imp (Head.guards L (snapshot k p b) c)
      (Head.guards L (snapshot k p (Merge.output k v b q)) (run k v q c))))

def copyProof (k : Nat) (L N table p b log bound v a d pivot h z y f x c : Term n) :
    Proof Δ (copyLaw k L N table p b log bound v a d pivot h z y f x c) :=
  .impIntro (.impIntro (.impIntro (copy v a d pivot h z
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

def copyInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (copyLaw k (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact copyProof k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Carry
end Right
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
