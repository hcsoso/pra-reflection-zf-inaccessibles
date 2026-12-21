import TimeTravelZF.CertificateReplyClean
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

variable {t : Term n}

/-- Open the suspended body at the exact number carried by the output. -/
def numberEntry (e : Proof Δ (.eq (lhs x) t))
    (h : Proof Δ (Truth.holds (Env.extended true w t) f)) :
    Proof Δ (Truth.entry w (tagTerm 11 f) x) := by
  have strip := Fusion.Form.strip (Δ := Δ) f w
  have arg := (mapOne .rightCode (mapOne .pred strip)).eqTrans (tailEq _ _)
  have opened := (mapTwo (Partial.Walk.run false) arg e).eqTrans
    ((Fusion.Form.start false _ t).eqTrans (Fusion.Form.openAt f w t))
  exact .conjIntro (Truth.change strip.symmEq (.conjIntro (inactive (by decide)) (inactive (by decide))))
    (.impIntro (PRA.under _ (Truth.change opened.symmEq h)))

def numberDeep {op : Program 2} (t : Term n)
    (body : Proof Δ (Parametric.valid op N p s log (Env.extended true w t) f x c))
    (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (node (header (tagTerm 11 f) (tagTerm 4 (Travel.pair t x)) w .zero)
      c .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  exact Deep.make _ _ (.conjIntro (numberEntry (leftField 4 t x) root)
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge