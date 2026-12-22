import TimeTravelZF.BoundaryTIProvenanceFrozenResolveAll

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Transfer.Funded (Model)
open Inaccessible.Induction.Provenance.Frozen.Registers (Listed terminalLeaf)
open TreeScan.Library
open Read (subject)
open Numeric.ArithmeticLeaf (Action extra matchesAt indexKey decode_key decodeKey)
variable {n k : Nat} {Δ : List (Formula n)} {u : Term n}
variable {sites₀ : List (Aux.F × Aux.Num)} {M : Model}
variable {init : Program 1} {rest scanner : Program 3}
variable {book : Inaccessible.Induction.Transfer.Book} {site : Site}
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500
set_option pp.maxSteps 165

namespace ArithmeticLeaf

def readTruth (u : Term n) :=
  let t := snd (snd u)
  Truth.checked (fst (Replay.data t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t))

def singleTruth (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (e : Stock.Entry) (valid : e.valid)
    (ok : Proof Δ (readTruth u)) (hit : Proof Δ (matchesAt e (subject u) (Read.context u))) :
    Proof Δ (enabledAt (Numeric.Menu.gate (single (sites₀ := sites₀) M k init rest scanner e valid).entry.key) u) := by
  obtain ⟨t,Γ⟩ := e
  have arith := valid.1
  have legal := valid.2 0 0
  cases t
  case calculate a b eqn =>
    let datum := Action.computeEq a b
    exact (Numeric.Menu.gateEq (datum.siteKey Γ eqn) _).eqTrans ((Action.detect datum Γ eqn _ _).give hit)
  case rowEq a b idx eqn =>
    let datum := Action.row a b idx
    exact (Numeric.Menu.gateEq (datum.siteKey Γ eqn) _).eqTrans ((Action.detect datum Γ eqn _ _).give hit)
  case nonzero a eqn =>
    let t := snd (snd u)
    exact .absurd (Library.Eval.impossible
      (Truth.equations (w := fst (Replay.data t)) (ctx := Read.context u)
        (xs := snd (Replay.inputs t)) (cs := fst (Replay.evidence t)) (Γ := Γ) ok
          (Proof.conjRight hit).symmEq)
      (t := a) (e := eqn) (o := 0) (m := 0) legal)
  all_goals exact False.elim (Bool.false_ne_true arith)

def compileTruth (base : Entry sites₀ M k init (extra rest) scanner)
    (rows : List Stock.Entry) (valid : Stock.Valid rows) (z : Stock.Entry) (mem : z ∈ rows)
    (ok : Proof Δ (readTruth u)) (hit : Proof Δ (matchesAt z (subject u) (Read.context u))) :
    Proof Δ (enabledAt (Numeric.Menu.gate (compile base rows valid).entry.key) u) := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | e :: tail =>
    have good : Stock.Valid tail := fun x h => valid x (List.mem_cons_of_mem e h)
    let head := single (sites₀ := sites₀) M k init rest scanner e (valid e (List.mem_cons_self ..))
    let more := compile base tail good
    by_cases agree : indexKey z = indexKey e
    · have eq := (decode_key z (valid z mem)).symm.trans
        ((congrArg decodeKey agree).trans (decode_key e (valid e (List.mem_cons_self ..))))
      subst z
      exact Blocked.front head.entry more.entry
        (singleTruth (sites₀ := sites₀) M k init rest scanner e (valid e mem) ok hit)
    · have tailMem := (List.mem_cons.mp mem).resolve_left (fun eq => agree (congrArg indexKey eq))
      exact Blocked.back head.entry more.entry (compileTruth base tail good z tailMem ok hit)
termination_by structural rows

end ArithmeticLeaf

namespace Complete
open Blocked.ArithmeticLeaf (readTruth)
variable (base : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)

def stockTruth (e : Stock.Entry) (mem : e ∈ ArithmeticLeaf.libraryStock book k)
    (ok : Proof Δ (readTruth u)) (hit : Proof Δ (matchesAt e (subject u) (Read.context u))) :
    Proof Δ (enabledAt (Numeric.Menu.gate (stock base).entry.key) u) :=
  ArithmeticLeaf.compileTruth (rest := (Numeric.GraphLeaf.graph (Numeric.GapLeaf.plan
    (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k
      (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))))) (stage10 base)
    (ArithmeticLeaf.libraryStock book k) (ArithmeticLeaf.validStock book k) e mem ok hit

def terminalTruth
    (eq : M.catalogue = Volume.bodies book)
    (old : Proof Δ (readTruth u))
    (loc : Listed k book site) (at₀ : Quoted.At k Δ u site) (rem : terminalLeaf site.tree) :
    Proof Δ (Hit base u) := by
  obtain ⟨tree,o,d,Γ⟩ := site
  cases tree
  case commonRoof => exact direct5 base (Numeric.Common.quoted at₀)
  case bankExists => exact direct4 base (Numeric.FreshBank.quoted at₀)
  case regular x y =>
    exact from1 base (Regular.accepts (rest := rest) (stage0 base) (op := ⟨x,y⟩) loc at₀)
  case least x y =>
    exact from0 base (Least.accepts (rest := rest) base (op := ⟨x,y⟩) eq loc at₀)
  case rowUp x y z =>
    exact from2 base (UpRow.accepts (rest := rest) (stage1 base) (op := ⟨x,y,z⟩) loc at₀)
  case bankSupply x y =>
    exact from3 base (SupplyRow.accepts (rest := (Numeric.UpRow.plan rest)) (stage2 base) (op := ⟨x,y⟩) loc at₀)
  case bankMember x y =>
    exact from6 base (DownLeaf.accepts (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 base) (op := .bank x y) loc at₀)
  case rowDown x y z =>
    exact from6 base (DownLeaf.accepts (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 base) (op := .down x y z) loc at₀)
  case predCases x =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .split x) loc at₀)
  case makeGap x y =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .make x y) loc at₀)
  case readGap x y =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .read x y) loc at₀)
  case trans i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .trans i j l) loc at₀)
  case edge i j =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .edge i j) loc at₀)
  case cover i j =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .cover i j) loc at₀)
  case refl i =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .refl i) loc at₀)
  case eqCoord i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .coord i j l) loc at₀)
  case eqMember i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .left i j l) loc at₀)
  case eqContainer i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .right i j l) loc at₀)
  case calculate | nonzero | rowEq =>
    exact fromStock base (stockTruth base _ (ArithmeticLeaf.inStock loc rfl) old (.conjIntro at₀.eq at₀.same.symmEq))
  all_goals exact False.elim rem

end Complete

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked
