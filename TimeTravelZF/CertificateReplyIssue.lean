import TimeTravelZF.CertificateReplyTicket
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

namespace Runtime
variable {r : Slot n} {v j : Term n}

open PRA.Specialize
open Provenance (subRise)
variable {m : Nat} {h t : Term n}


def stableNegative (p : Proof Δ (ticket G r log v w f)) :
    Proof Δ (stable G labels log w (tagTerm 8 f) (leaf w (tagTerm 8 f) r.value r.pointer)) := by
  refine .conjIntro (.allIntro (.impIntro ?_))
    (negative (labels := labels) p.conjLeft p.conjRight).conjRight
  have ext : Proof (extendsLog (rise log) (.var 0) :: Δ.map Formula.weaken)
      (extendsLog (rise log) (.var 0)) := .logical (.premise .zero)
  have lifted := Provenance.Frozen.Registers.liftProof p
  rw [liftTicket] at lifted
  have later := transferSaved ext (PRA.under _ lifted.conjRight)
  have issued := useSaved (PRA.under _ lifted.conjLeft) later
  have e : rise (leaf w (tagTerm 8 f) r.value r.pointer).tree =
      (leaf (rise w) (tagTerm 8 (rise f)) (liftSlot r).value (liftSlot r).pointer).tree := by
    rw [← pointerRise]
    simp only [leaf,header,node,tagTerm,Travel.pair,liftSlot,rise,
      Term.rename_binary,Term.rename_zero,renameNum]
  rw [e]
  simp only [leaf,tagTerm,rise,Term.rename_binary,renameNum]
  exact towerLeaf (j := 8) (by decide) issued

def issue {D : PairData n} (log j : Term n)
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (paid : Proof Δ (Internal.lower G.budget (.unary .succ (Funding.required f))))
    (free : Proof Δ (clean G f (Env.obj (receiver j w)) w)) :
    let r := allocate G D log w f j
    let next := appendSlot log r
    Proof Δ (.conj (extendsLog log next)
      (stable G labels next w (tagTerm 8 f) (leaf w (tagTerm 8 f) r.value r.pointer))) :=
  .conjIntro (append _ _) (stableNegative (v := receiver j w) (r := allocate G D log w f j)
    (.conjIntro free (save log j data env paid)))

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge