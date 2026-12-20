import TimeTravelZF.BoundaryTIProvenanceFrozenRowCoverage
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

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)


namespace Blocked
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open TimeTravelZF.Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen renaming departure → jumpResult, stored → savedJournal
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (dataAt finalAt forceNumber reject)
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → branchPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck
variable {sites₀ : List (Aux.F × Aux.Num)}
variable {M : Model}


open Ledger
open TimeTravelZF.Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (Listed)
open TreeScan.Library
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {book : TimeTravelZF.Inaccessible.Induction.Transfer.Book} {site : Site}
namespace ArithmeticLeaf
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming register → checkedRegister, advanced → advancedAt
open Ledger Path.Retain
open Numeric.ArithmeticLeaf (Action extra matchesAt impossible indexKey decode_key decodeKey)
variable {aa bb : Aux.Num} {eqn : Aux.Equation} {j₀ : Nat}
def Covers (M : Model) (k : Nat) (init : Program 1) (scanner : Program 3) (key : Program 2) (e : Stock.Entry) :=
  ∀ {m : Nat} {Ξ : List (Formula m)} {driver fallback : Program 3} {a table u : Term m},
    Proof Ξ (checkedRegister M k init driver fallback scanner a table u) →
    Proof Ξ (matchesAt e (subject u) (Read.context u)) →
    Proof Ξ (enabledAt (Menu.gate key) u)

structure Single (sites₀ : List (Aux.F × Aux.Num)) (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) (e : Stock.Entry) where
  entry : Entry sites₀ M k init (extra rest) scanner
  covers : Covers M k init scanner entry.key e

def exclude {o m : Nat} {R₀ : Formula n}
    (old : Proof Δ (checkedRegister M k init rest fallback scanner a table u))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) (Read.context u)))
    (bad : (Aux.Tree.nonzero aa eqn).check o m Γ = true) : Proof Δ R₀ := by
  have pre := Proof.conjLeft (Proof.conjLeft old)
  have rows := Proof.conjLeft (Proof.conjRight pre)
  have info := Proof.conjRight (Proof.conjRight pre)
  have chk := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight (Proof.conjRight info))
  exact impossible (.conjIntro rows (.conjIntro chk deep)) same bad

def single (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) (e : Stock.Entry)
    (valid : e.valid) : Single sites₀ M k init rest scanner e := by
  obtain ⟨t,Γ⟩ := e
  have arith := valid.1
  have ok := valid.2 0 0
  cases t
  case calculate a b eqn =>
    let datum := Action.computeEq a b
    have good : (datum.tree eqn).check 0 0 Γ = true := ok
    exact ⟨handler M k init rest scanner good,fun _ site =>
      (Menu.gateEq (datum.siteKey Γ eqn) _).eqTrans ((Action.detect datum Γ eqn _ _).give site)⟩
  case rowEq a b idx eqn =>
    let datum := Action.row a b idx
    have good : (datum.tree eqn).check 0 0 Γ = true := ok
    exact ⟨handler M k init rest scanner good,fun _ site =>
      (Menu.gateEq (datum.siteKey Γ eqn) _).eqTrans ((Action.detect datum Γ eqn _ _).give site)⟩
  case nonzero a eqn =>
    refine ⟨Indexed.empty M k init (extra rest) scanner,?_⟩
    intro m Ξ driver fallback a₀ table u old site
    exact exclude (aa := a) (eqn := eqn) (Γ := Γ) (o := 0) (m := 0) old
      (Proof.conjRight site).symmEq ok
  all_goals exact False.elim (Bool.false_ne_true arith)

structure Compiled (sites₀ : List (Aux.F × Aux.Num)) (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (rows : List Stock.Entry) where
  entry : Entry sites₀ M k init (extra rest) scanner
  covers : ∀ e ∈ rows, Covers M k init scanner entry.key e

def compile (base : Entry sites₀ M k init (extra rest) scanner)
    (rows : List Stock.Entry) (valid : Stock.Valid rows) :
    Compiled sites₀ M k init rest scanner rows := by
  match rows with
  | [] => exact ⟨base,fun _ h => False.elim (List.not_mem_nil h)⟩
  | e :: tail =>
    let head := single (sites₀ := sites₀) M k init rest scanner e (valid _ (List.mem_cons_self ..))
    let more := compile base tail (fun z h => valid z (List.mem_cons_of_mem _ h))
    refine ⟨Blocked.first head.entry more.entry,?_⟩
    intro z hz m Ξ driver fallback a table u old site
    by_cases agree : indexKey z = indexKey e
    · have eq := (decode_key z (valid z hz)).symm.trans
        ((congrArg decodeKey agree).trans (decode_key e (valid e (List.mem_cons_self ..))))
      subst z
      exact Blocked.front _ _ (head.covers old site)
    · have mem := (List.mem_cons.mp hz).resolve_left (fun eq => agree (congrArg indexKey eq))
      exact Blocked.back _ _ (more.covers z mem old site)
termination_by structural rows

def keepBase (base : Entry sites₀ M k init (extra rest) scanner)
    (rows : List Stock.Entry) (ok : Stock.Valid rows)
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (compile base rows ok).entry.key) u) := by
  match rows with
  | [] => exact hit
  | r :: tail =>
    have good : Stock.Valid tail := fun e h => ok e (List.mem_cons_of_mem r h)
    exact Blocked.back (single (sites₀ := sites₀) M k init rest scanner r (ok r (List.mem_cons_self ..))).entry
      (compile base tail good).entry (keepBase base tail good hit)
termination_by structural rows





def libraryStock (book : TimeTravelZF.Inaccessible.Induction.Transfer.Book) (k : Nat) :=
  Numeric.ArithmeticLeaf.atSite (Volume.start book) ++ (Index.collect Numeric.ArithmeticLeaf.atSite ++ Numeric.ArithmeticLeaf.catalogue k)

theorem validStock (book : TimeTravelZF.Inaccessible.Induction.Transfer.Book) (k : Nat) :
    Stock.Valid (libraryStock book k) := by
  refine Stock.append (Stock.collectValid (Volume.valid book).2)
    (Stock.append ?_ (Numeric.ArithmeticLeaf.valid k))
  intro e h
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp h
  exact Stock.collectValid (Index.valid i).2 e mem

theorem includedStock (loc : Listed k book site) : Numeric.ArithmeticLeaf.atSite site ⊆ libraryStock book k := by
  intro e h
  cases loc with
  | ordinary lt p => exact List.mem_append_right _ (List.mem_append_right _
      (Numeric.ArithmeticLeaf.listed (.inr ⟨_,_,lt,p⟩) h))
  | tower p => exact List.mem_append_right _ (List.mem_append_right _
      (Numeric.ArithmeticLeaf.listed (.inl ⟨_,p⟩) h))
  | fixed p => exact List.mem_append_right _ (List.mem_append_left _
      (Index.collected Numeric.ArithmeticLeaf.atSite _ (Numeric.ArithmeticLeaf.included p h)))
  | matrix p => exact List.mem_append_left _ (Numeric.ArithmeticLeaf.included p h)

theorem inStock (loc : Listed k book site) (arith : Stock.arithmetic site.tree = true) :
    (⟨site.tree,site.gamma⟩ : Stock.Entry) ∈ libraryStock book k := by
  apply includedStock loc
  obtain ⟨t,o,m,g⟩ := site
  cases t <;> first | exact List.mem_cons_self .. | exact False.elim (Bool.false_ne_true arith)

variable (base : Entry sites₀ M k init (extra rest) scanner)
def install (book : TimeTravelZF.Inaccessible.Induction.Transfer.Book) :=
  compile base (libraryStock book k) (validStock book k)

def accepts {rest₀ : Program 3} (loc : Listed k book site) (arith : Stock.arithmetic site.tree = true)
    (at₀ : Quoted.At k Δ u site)
    (old : Proof Δ (checkedRegister M k init rest₀ fallback scanner a table u)) :
    Proof Δ (enabledAt (Menu.gate (install base book).entry.key) u) :=
  (install base book).covers _ (inStock loc arith) old (.conjIntro at₀.eq at₀.same.symmEq)

end ArithmeticLeaf

end Blocked
end Table

end OrdinaryRoute

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
end Outer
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
