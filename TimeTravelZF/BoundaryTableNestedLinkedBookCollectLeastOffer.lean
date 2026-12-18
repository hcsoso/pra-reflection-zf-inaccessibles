import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastDescend
import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReply

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum.NestedAnswer
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (verified)
variable {k : Nat} {table bound : Term n}

def number {A : F} (e : Proof Δ (.eq (lhs x) t))
    (body : Proof Δ (Nested.tree k N table p b s log bound (Env.extended true y t) (val (form A)) q a))
    (h : Proof Δ (Deep.ok a)) :
    Proof Δ (Deep.ok (node (header (tagTerm 11 (val (form A))) x y z) a .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  exact Deep.make _ _ (.conjIntro
    (Truth.ofNumber (Encode.tag 11 (Encode.ident (form A))) (Truth.introduce e root))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))

def offer (A : F)
    (yes : Proof Δ (verified k labels N table p b s log bound (frame w i) (val (form A)) x c))
    (no : Proof Δ (verified k labels N table p b s log bound (frame w i) (neg (question A)) y d)) :
    Proof Δ (verified k labels N table p b s log bound w (goal A) (argument i x y) (offerTree A w i x y c d)) := by
  have pair₀ := Nested.combine .zero (Proof.conjLeft yes) (Proof.conjLeft no)
  have join := Encode.tag 9 (Encode.join (Encode.ident (Δ := Δ) (form A))
    (Encode.tag 8 (Encode.tag 11 (Encode.ident (form (lowerBody A))))))
  have body := Parametric.relabel (.refl _) join.symmEq (.refl _) pair₀
  have l := Proof.conjRight yes
  have r := Proof.conjRight no
  exact .conjIntro (Nested.packNumber .zero .zero body)
    (.conjIntro (.conjIntro
      (Physical.number (Physical.combine (.conjLeft (.conjLeft l)) (.conjLeft (.conjLeft r))))
      (TreeCheck.number (TreeCheck.combine (.conjRight (.conjLeft l)) (.conjRight (.conjLeft r)))))
      (number (A := .conj A (.neg (Least.smaller A))) (leftField 4 _ _) body
        (Deep.combine (.conjRight l) (.conjRight r))))

def start (A : F) (t : Num)
    (h : Proof Δ (verified k labels N table p b s log bound w (val (form (A.instN t))) x c)) :
    let level := Truth.value w t
    Proof Δ (verified k labels N table p b s log bound (frame w level) (val (form A)) x
      (NumericLift.rebuild A (frame w level) x c)) :=
  TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.inverse A (ZF.push t Signed.Term.var) (Proof.conjLeft (Env.extendEq true w _)).symmEq
    ((Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.numberInstance A t (.refl _)).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)) h

def rejectZero (A : F) (h : Proof Δ (verified k labels N table p b s log bound (frame w .zero) (question A) x c)) :
    Proof Δ R :=
  .absurd (.impElim (.succNotZero _) (withinZero (.conjLeft (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.descend A h))))

def select (A : F) (xs : Term n)
    (h : Proof Δ (verified k labels N table p b s log bound (frame w j) (question A) x c))
    (slot : Proof Δ (Internal.lower j (.unary .succ (lhs x))) →
      Proof Δ (verified k labels N table p b s log bound (frame w (lhs x)) (neg (question A))
        (Env.get xs (.unary .succ (lhs x))) d)) :
    let i := lhs x
    let witness := rhs (rhs x)
    let no := Env.get xs (.unary .succ i)
    Proof Δ (verified k labels N table p b s log bound w (goal A) (argument i witness no)
      (offerTree A w i witness no (answer A w x c) d)) := by
  have result := TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.descend A h
  exact offer A (.conjRight result) (slot (.conjLeft result))

def first (A : F) (t : Num) (xs : Term n)
    (h : Proof Δ (verified k labels N table p b s log bound w (val (form (A.instN t))) x c))
    (slot : Proof Δ (verified k labels N table p b s log bound (frame w (Truth.value w t)) (neg (question A))
        (Env.get xs (.unary .succ (Truth.value w t))) d)) :
    let i := Truth.value w t
    let no := Env.get xs (.unary .succ i)
    Proof Δ (verified k labels N table p b s log bound w (goal A) (argument i x no)
      (offerTree A w i x no (NumericLift.rebuild A (frame w i) x c) d)) :=
  offer A (start A t h) slot
end Minimum.NestedAnswer

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
