import TimeTravelZF.CertificateReplyExtension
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


def identity (g : Term n) : Proof Δ (extendsLog g g) :=
  .conjIntro (withinSelf _) (.allIntro (.impIntro (.logical (.premise .zero))))

def append (g t : Term n) : Proof Δ (extendsLog g (Travel.snoc g t)) := by
  refine .conjIntro (replaceBound (Travel.Birth.length g t).symmEq (.refl _)
    (withinNext (withinSelf _))) (.allIntro ?_)
  have e : rise (Travel.snoc g t) = Travel.snoc (rise g) (rise t) := by
    simp only [rise,Travel.snoc,TreeScan.push,Term.rename_binary,Term.rename_zero]
  rw [e]
  exact .impIntro (Travel.Birth.keep _ (.logical (.premise .zero)))

def chain (p : Proof Δ (extendsLog g h)) (q : Proof Δ (extendsLog h t)) :
    Proof Δ (extendsLog g t) := by
  refine .conjIntro (extendBound q.conjLeft p.conjLeft) (.allIntro ?_)
  have l := Provenance.Frozen.Registers.liftProof p.conjRight
  have m := Provenance.Frozen.Registers.liftProof q.conjRight
  rw [liftRetained] at l m
  exact .impIntro (.impElim (PRA.under _ (specialize m (.var 0)))
    (.impElim (PRA.under _ (specialize l (.var 0))) (.logical (.premise .zero))))

def transferTicket (p : Proof Δ (extendsLog g h))
    (q : Proof Δ (ByTable.holds N tab s g f x t c w v)) :
    Proof Δ (ByTable.holds N tab s h f x t c w v) := by
  have hit := q.conjRight.conjLeft
  exact .conjIntro q.conjLeft (.conjIntro
    (.conjIntro (extendBound p.conjLeft hit.conjLeft)
      (.conjIntro (transferSlot p hit.conjRight.conjLeft) hit.conjRight.conjRight))
    q.conjRight.conjRight)

def transferSaved (p : Proof Δ (extendsLog g h)) (q : Proof Δ (r.saved G g v w f)) :
    Proof Δ (r.saved G h v w f) :=
  .conjIntro (transferTicket p q.conjLeft) (.conjIntro q.conjRight.conjLeft
    (.conjIntro (extendBound p.conjLeft q.conjRight.conjRight.conjLeft)
      q.conjRight.conjRight.conjRight))

def transferDestination (p : Proof Δ (extendsLog g h))
    (q : Proof Δ (destination (G.update g) w f x c)) :
    Proof Δ (destination (G.update h) w f x c) := by
  have a := q.conjLeft.conjLeft
  have b := q.conjLeft.conjRight
  have page := b.conjRight.conjRight
  exact .conjIntro (.conjIntro
    (.conjIntro (transferTicket p a.conjLeft) a.conjRight)
    (.conjIntro (extendBound p.conjLeft b.conjLeft)
      (.conjIntro b.conjRight.conjLeft (.conjIntro (transferTicket p page.conjLeft) page.conjRight))))
    q.conjRight

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge