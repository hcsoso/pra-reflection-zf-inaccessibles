import TimeTravelZF.CertificateArchiveTrial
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

/-- The argument is the entire numerical key, including the offset. -/
def receiver (j w : Term n) :=
  Env.packed (.binary .nodeCode j .zero) .zero .zero (pair (Env.obj w) (Env.nums w))

def receiverEq (j w : Term n) :
    Proof Δ (.conj (.eq (Env.obj w) (Env.obj (receiver j w)))
      (.eq (Env.nums w) (Env.nums (receiver j w)))) := by
  have e := Env.unpack (Δ := Δ) (Proof.refl (receiver j w))
  exact .conjIntro (Proof.conjLeft e).symmEq (Proof.conjRight e).symmEq

def allocate (G : Site n) (D : PairData n) (log w f : Term n) (j : Term n) : Slot n :=
  let y := receiver j w
  ⟨Initial.token D.key D.mark y .zero,
    Initial.memo G.level G.budget D.key D.mark D.page D.first D.second y .zero,
    reference log f .zero .zero .zero, Env.obj y, D.page, .zero,
    D.first,D.second,G.budget, Grid.indices D.key,Grid.indices D.mark⟩

def save {D : PairData n} (log : Term n) (j : Term n)
    (data : Proof Δ (D.ready G)) (env : Proof Δ (Env.live D.key (Env.obj w)))
    (paid : Proof Δ (Internal.lower G.budget (.unary .succ (Funding.required f)))) :
    let r := allocate G D log w f j
    Proof Δ (r.saved G (appendSlot log r) (receiver j w) w f) := by
  let y := receiver j w
  have dims := Proof.conjRight data
  have times := Proof.conjRight (Proof.conjRight dims)
  have last := Proof.conjRight times
  have eq := receiverEq (Δ := Δ) j w
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have ticket := Initial.ticket G.table log y .zero .zero link (.conjLeft dims)
    (.conjLeft (.conjRight dims)) (.conjRight last)
    (Env.liveMap (Proof.conjLeft eq).symmEq env) (withinPrev paid)
  have src := sourceEq (Δ := Δ) log f .zero .zero .zero
  have room := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode src.symmEq))) paid
  exact .conjIntro ticket (.conjIntro (Proof.conjRight eq).symmEq
    (.conjIntro (Nested.Shelf.Fresh.referenceBound _ _ _ _ _ _)
      (.conjIntro (.conjLeft times) (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link)
        (.conjIntro (Nested.freePin _ (.conjLeft last)) room)))))


theorem literal (G : Site n) (D : PairData n) (log w f : Term n) (i : Nat) :
    allocate G D log w f (.numeral (10+i)) = fresh G D log w f i := rfl

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge