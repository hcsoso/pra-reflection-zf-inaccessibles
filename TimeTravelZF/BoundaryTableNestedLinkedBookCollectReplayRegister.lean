import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplaySubst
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

namespace Replay
variable {next : Term n}

def pack (pc x log labels w shelf ctx xs cs : Term n) :=
  pair labels (Decode.branch pc x w ctx xs cs log shelf)

def schema (k : Nat) (init : Program 1) (rest decide scanner : Program 3) : Formula 12 :=
  active k init rest decide scanner (.var 9) (.var 10) (.var 11) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def values (pc x log labels w shelf ctx xs cs a i table : Term n) : Fin 12 → Term n :=
  (Fin.cases pc (Fin.cases x (Fin.cases log (Fin.cases labels (Fin.cases w (Fin.cases shelf (Fin.cases ctx (Fin.cases xs (Fin.cases cs (Fin.cases a (Fin.cases i (Fin.cases table Fin.elim0))))))))))))

theorem instantiate (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :
    (schema k init rest decide scanner).subst (values pc x log labels w shelf ctx xs cs a i table) =
      active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs := by
  unfold schema
  rw [activeSubst]
  rfl

def headPair (t : Term n) := fst (snd (snd t))
def data (t : Term n) := snd (snd (snd t))
def inputs (t : Term n) := fst (snd (data t))
def evidence (t : Term n) := snd (snd (data t))
def books (t : Term n) := snd (evidence t)

def state (k : Nat) (init : Program 1) (rest decide scanner : Program 3) (a i table t : Term n) :=
  active k init rest decide scanner a i table (fst (headPair t)) (snd (headPair t))
    (fst (books t)) (fst t) (fst (data t)) (snd (books t)) (fst (inputs t)) (snd (inputs t)) (fst (evidence t))

theorem stateFree (k : Nat) (init : Program 1) (rest decide scanner : Program 3) (a i table t : Term n) :
    QuantifierFree (state k init rest decide scanner a i table t) :=
  free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem stateSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table t : Term n) :
    (state k init rest decide scanner a i table t).subst σ =
      state k init rest decide scanner (a.subst σ) (i.subst σ) (table.subst σ) (t.subst σ) := by
  simp only [state,activeSubst,headPair,books,inputs,evidence,data,fst,snd,Term.subst_unary]

open Annotation (consEq)

def store (eq : Proof Δ (.eq t (pack pc x log labels w shelf ctx xs cs)))
    (ok : Proof Δ (active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (state k init rest decide scanner a i table t) := by
  have lbl := leftField eq
  have branch := rightField (rightField eq)
  have addr := leftField branch
  have frame := rightField branch
  have pairIn := leftField (rightField frame)
  have certs := rightField (rightField frame)
  have pages := rightField certs
  unfold state at ⊢
  rw [← instantiate] at ok ⊢
  refine Annotation.transport (A := schema k init rest decide scanner)
    (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ ok
  exact consEq (leftField addr).symmEq (consEq (rightField addr).symmEq (consEq (leftField pages).symmEq
    (consEq lbl.symmEq (consEq (leftField frame).symmEq (consEq (rightField pages).symmEq
    (consEq (leftField pairIn).symmEq (consEq (rightField pairIn).symmEq (consEq (leftField certs).symmEq
    (fun _ => .refl _)))))))))

def unpack (eq : Proof Δ (.eq t (pack pc x log labels w shelf ctx xs cs)))
    (ok : Proof Δ (state k init rest decide scanner a i table t)) :
    Proof Δ (active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have lbl := leftField eq
  have branch := rightField (rightField eq)
  have addr := leftField branch
  have frame := rightField branch
  have pairIn := leftField (rightField frame)
  have certs := rightField (rightField frame)
  have pages := rightField certs
  unfold state at ok
  rw [← instantiate] at ok ⊢
  refine Annotation.transport (A := schema k init rest decide scanner)
    (free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ ok
  exact consEq (leftField addr) (consEq (rightField addr) (consEq (leftField pages)
    (consEq lbl (consEq (leftField frame) (consEq (rightField pages)
    (consEq (leftField pairIn) (consEq (rightField pairIn) (consEq (leftField certs)
    (fun _ => .refl _)))))))))

end Replay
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
