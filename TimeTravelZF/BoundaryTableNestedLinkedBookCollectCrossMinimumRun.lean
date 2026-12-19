import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMinimumRows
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
variable {dst : Row n}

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

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Lower
open Left.Register (clock papers localData clauses)
open Service.Least (two formulas replies certificates)
open Ledger.Minimum.Gate (catalog)
open Select (ctxOfCall csOf keyOf stackOf originOf)

def routed (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a table t q : Term n) :=
  let E := Call.requestAt k other rest
  let D := Call.responseAt k alternate fallback
  Service.Redirected.armed k init E D scanner (Left.Register.redirector k init E D)
    a (.unary .succ (clock t)) table (fst (papers t)) (snd (papers t)) (stackOf t) q

def advanced (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a table t u : Term n) :=
  Formula.conj (.eq (clock u) (.unary .succ (clock t)))
    (Vault.state k init other rest alternate fallback scanner a table u)

set_option maxHeartbeats 4200000 in
def restart (A : Aux.F)
    (old : Proof Δ (Vault.state k init other rest alternate fallback scanner a table t))
    (test₂ : Proof Δ (Left.Register.modeAt 2 t))
    (pre : Proof Δ (routed k init other rest alternate fallback scanner a table t q))
    (match₀ : Proof Δ (Select.hit k A a t u q)) :
    Proof Δ (advanced k init other rest alternate fallback scanner a table t u) := by
  let pol := Left.policyAt k init other rest alternate fallback
  let z := Left.Register.selected t
  have dual := Proof.conjLeft old
  have cells := Proof.conjRight old
  have zero := Proof.conjLeft test₂
  have gate := Proof.conjLeft match₀
  have eq := Proof.conjLeft (Proof.conjRight match₀)
  have cmd := Proof.conjRight (Proof.conjRight match₀)
  have src := Proof.conjRight (Left.Register.enter (Proof.conjLeft dual))
  have h := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight src))) zero)
  have routes := Proof.conjLeft (Proof.conjRight (Proof.conjRight h))
  have found := Service.Least.Routing.matching (t := note z) (r := refAt (fst z)) routes (.conjRight test₂)
  have tree := rows A dual cells zero gate found
  have ins := Service.Least.recover A src zero gate
  have ready := Left.Register.indirect (Select.accept pre cmd)
  have back := Answer.Queue.receive dual
  have funds := Refill.renewedFunds (policy := pol) (a := a) (i := clock t)
    (args := ctxOfCall t) (certs := csOf t) (f := keyOf t) (.conjLeft back) (.refl _)
  have tapes := Proof.conjRight (Proof.conjRight (Proof.conjRight back))
  have scan := Proof.conjLeft (Vault.restoreTail dual cells)
  have state : Proof Δ (Vault.state k init other rest alternate fallback scanner a table (compute k A a t)) :=
    Refill.reload (init := init) (other := other) (rest := rest) (alternate := alternate)
      (fallback := fallback) (scanner := scanner) ready ins funds scan tree (.conjLeft tapes) (.conjRight tapes)
  exact .conjIntro (Annotation.head (Annotation.head eq))
    (.conjIntro (Left.Dual.move eq.symmEq (.conjLeft state)) (Vault.move eq.symmEq (.conjRight state)))

def dispatchList (L : List Aux.F) {Γ : List (Formula n)}
    (old : Proof Γ (Vault.state k init other rest alternate fallback scanner a table t))
    (test₂ : Proof Γ (Left.Register.modeAt 2 t))
    (pre : Proof Γ (routed k init other rest alternate fallback scanner a table t q))
    (ok : Proof Γ (Select.choices k a t u q L)) :
    Proof Γ (advanced k init other rest alternate fallback scanner a table t u) := by
  match L with
  | [] => exact .absurd ok
  | A :: tail =>
    let P := Select.hit k A a t u q
    let Q := Select.choices k a t u q tail
    refine casesOf (P := P) (Q := Q) ok ?_ ?_
    · exact restart A (PRA.under P old) (PRA.under P test₂) (PRA.under P pre) (.logical (.premise .zero))
    · exact dispatchList tail (PRA.under Q old) (PRA.under Q test₂) (PRA.under Q pre) (.logical (.premise .zero))
termination_by structural L

def run (old : Proof Δ (Vault.state k init other rest alternate fallback scanner a table t))
    (test₂ : Proof Δ (Left.Register.modeAt 2 t)) :
    Proof Δ (advanced k init other rest alternate fallback scanner a table t
      (.binary (program k catalog) a t)) := by
  have pre := Select.prepare old test₂
  exact dispatchList catalog old test₂ (.conjLeft pre) (.conjRight pre)

def runLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a table t : Term n) :=
  Formula.imp (Vault.state k init other rest alternate fallback scanner a table t)
    (.imp (Left.Register.modeAt 2 t) (advanced k init other rest alternate fallback scanner a table t
      (.binary (program k catalog) a t)))

def runInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (runLaw k init other rest alternate fallback scanner (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (run (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
end Lower
end Vault
end Cross

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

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
