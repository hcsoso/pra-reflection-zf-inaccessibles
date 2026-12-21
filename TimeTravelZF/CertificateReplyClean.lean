import TimeTravelZF.CertificateReplySaved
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

open ObjectWalk

def cleanAtom {q : Nat} (lo : 5 < q) (hi : q < 8) (t : Term n) :
    Proof Δ (clean G (tagTerm q t) v w) :=
  .conjIntro (makeNumberAtom q lo hi t _ t _ _) (makeNumberAtom q lo hi t _ t _ _)

def cleanNeg (h : Proof Δ (clean G f v w)) : Proof Δ (clean G (tagTerm 8 f) v w) :=
  .conjIntro (Pass.negate h.conjLeft) (Pass.negate h.conjRight)

def cleanAnd (l : Proof Δ (clean G f v w)) (m : Proof Δ (clean G g v w)) :
    Proof Δ (clean G (joinCode 9 f g) v w) :=
  .conjIntro (Pass.combine l.conjLeft m.conjLeft) (Pass.combine l.conjRight m.conjRight)

def cleanExists (h : Proof Δ (clean G f v w)) : Proof Δ (clean G (tagTerm 11 f) v w) :=
  .conjIntro (Pass.quantifyNumber h.conjLeft) (Pass.quantifyNumber h.conjRight)

def cleanCast (e : Proof Δ (.eq f g)) (h : Proof Δ (clean G f v w)) : Proof Δ (clean G g v w) :=
  .conjIntro (changeCompare e e h.conjLeft) (changeCompare e e h.conjRight)

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge