import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossContinue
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
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace Dual
open Register (pack clock papers localData clauses values stamp nextLeft nextRight modeAt compute program execute)
open Annotation (consEq)
def valid (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  Formula.conj (Register.valid k init other rest alternate fallback scanner a i table log labels tape w shelf args vals certs f origin)
    (Cross.Check.protectedAt k (policyAt k init other rest alternate fallback) a i tape w args vals certs)

theorem free (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :
    QuantifierFree (valid k init other rest alternate fallback scanner a i table log labels tape w shelf args vals certs f origin) := by
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.imp | apply QuantifierFree.falsum | exact .eq _ _

set_option maxHeartbeats 3500000 in
theorem subst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :
    (valid k init other rest alternate fallback scanner a i table log labels tape w shelf args vals certs f origin).subst σ =
      valid k init other rest alternate fallback scanner (a.subst σ) (i.subst σ) (table.subst σ) (log.subst σ) (labels.subst σ) (tape.subst σ) (w.subst σ) (shelf.subst σ) (args.subst σ) (vals.subst σ) (certs.subst σ) (f.subst σ) (origin.subst σ) := by
  simp only [valid, Register.subst, Cross.Check.protectedAt,Cross.Check.current,Cross.Check.rows,
    Parametric.Checked.checks,Cross.Check.Cells.valid,Entries.allAt,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Context.base,ProofTree.config,Travel.mapped,Grid.indices,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,parts,controls,width,
    Batch.Mixed.now,Generate.decode,Batch.Mixed.reg,inputSubst,size,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def schema (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) : Formula 13 :=
  valid k init other rest alternate fallback scanner
    (.var 11) (.var 0) (.var 12) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

theorem inst (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a i table log labels tape w shelf args vals certs f origin : Term n) :
    (schema k init other rest alternate fallback scanner).subst (Register.values i log labels tape w shelf args vals certs f origin a table) =
      valid k init other rest alternate fallback scanner a i table log labels tape w shelf args vals certs f origin := by
  unfold schema
  rw [subst]
  rfl

def state (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a table t : Term n) :=
  valid k init other rest alternate fallback scanner a (clock t) table (fst (papers t)) (snd (papers t))
    (fst (localData t)) (fst (snd (localData t))) (snd (snd (localData t)))
    (fst (fst (clauses t))) (snd (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

theorem stateFree (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a table t : Term n) :
    QuantifierFree (state k init other rest alternate fallback scanner a table t) :=
  free k init other rest alternate fallback scanner _ _ _ _ _ _ _ _ _ _ _ _ _

theorem stateSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a table t : Term n) :
    (state k init other rest alternate fallback scanner a table t).subst σ =
      state k init other rest alternate fallback scanner (a.subst σ) (table.subst σ) (t.subst σ) := by
  simp only [state,subst,clock,papers,localData,clauses,fst,snd,Term.subst_unary]

def write (eq : Proof Δ (.eq t (Register.pack i log labels tape w shelf args vals certs f origin)))
    (old : Proof Δ (valid k init other rest alternate fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (state k init other rest alternate fallback scanner a table t) := by
  have top := leftField eq
  have pages := rightField top
  have data := leftField (rightField eq)
  have ctx := rightField data
  have more := rightField (rightField eq)
  have args₀ := leftField more
  have rest₀ := rightField more
  have dest := rightField rest₀
  unfold state at ⊢
  rw [← inst] at old ⊢
  refine Annotation.transport (A := schema k init other rest alternate fallback scanner) (free k init other rest alternate fallback scanner _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ old
  exact consEq (leftField top).symmEq (consEq (leftField pages).symmEq (consEq (rightField pages).symmEq (consEq (leftField data).symmEq (consEq (leftField ctx).symmEq (consEq (rightField ctx).symmEq (consEq (leftField args₀).symmEq (consEq (rightField args₀).symmEq (consEq (leftField rest₀).symmEq (consEq (leftField dest).symmEq (consEq (rightField dest).symmEq (fun _ => .refl _)))))))))))

end Dual
end Left
end MobilePair
end Ticket
end SetReply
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
