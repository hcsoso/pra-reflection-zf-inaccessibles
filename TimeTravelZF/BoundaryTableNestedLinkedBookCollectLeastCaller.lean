import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRenew
import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReceiver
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

open ObjectWalk

def align (eq : Proof Δ (Context.equalEnv y w))
    (old : Proof Δ (ByTable.caller N table s log f x t r v u g w (Env.obj w))) :
    Proof Δ (ByTable.caller N table s log f x t r v u g y (Env.obj y)) := by
  have data := Proof.conjRight old
  have E := Proof.conjRight data
  have V := Proof.conjRight E
  have obj := Proof.conjLeft eq
  have num := Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq (Proof.refl g)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft data)
    (.conjIntro ((Proof.conjLeft E).eqTrans num)
      (.conjIntro (Pass.bindings (.refl _) obj (.conjLeft V))
        (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

def rebase {m : Term n} (A : F) (j : Term n)
    (call : Proof Δ (ByTable.caller N table s log f x t r v m (question A) (frame w i) (Env.obj (frame w i)))) :
    Proof Δ (ByTable.caller N table s log f x t r v m (trial A i) (frame w j) (Env.obj (frame w j))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Track.Batch.changeRight (expandQuestion A) (Proof.conjRight E)
  have obj := shiftReader (Δ := Δ) w i j
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data) (trialShape A i))
    (.conjIntro ((Proof.conjLeft E).eqTrans (trialAgreement A w i j))
      (.conjIntro (Pass.bindings (.refl _) obj (replaceTest (testPayload i) (.conjLeft V)))
        (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (replaceTest (testPayload i) (.conjRight V))))))

def restore {m : Term n} (A : F)
    (call : Proof Δ (ByTable.caller N table s log f x t r v m (trial A i) (frame w j) (Env.obj (frame w j)))) :
    Proof Δ (ByTable.caller N table s log f x t r v m (question A) (frame w i) (Env.obj (frame w i))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Proof.conjRight E
  have obj := shiftReader (Δ := Δ) w j i
  refine .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse (trialShape A i))) (.conjIntro
    ((Proof.conjLeft E).eqTrans (trialAgreement A w i j).symmEq) ?_))
  exact Track.Batch.changeRight (expandQuestion A).symmEq
    (.conjIntro (Pass.bindings (.refl _) obj (replaceTest oldPayload (.conjLeft V)))
      (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
        (replaceTest oldPayload (.conjRight V))))

def liftReceiver {m : Term n} (A : F) (j : Term n)
    (call : Proof Δ (ByTable.caller N table s log f d t r v m (goal A) w (Env.obj w))) :
    Proof Δ (ByTable.caller N table s log f d t r v m (liftedGoal A) (frame w j) (Env.obj (frame w j))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Numerical.bothTests (Aux.leastNumber A) nextVar
    (Track.Batch.changeRight (goalEq A).symmEq (Proof.conjRight E))
  have obj := Proof.conjLeft (Env.extendEq (Δ := Δ) true w j)
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data) (receiverShape A))
    (.conjIntro ((Proof.conjLeft E).eqTrans (receiverLink A w j).symmEq)
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) obj (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

def lowerReceiver {m : Term n} (A : F)
    (call : Proof Δ (ByTable.caller N table s log f d t r v m (liftedGoal A) (frame w j) (Env.obj (frame w j)))) :
    Proof Δ (ByTable.caller N table s log f d t r v m (goal A) w (Env.obj w)) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Track.Batch.changeRight (goalEq A)
    (NumericLift.inverseTests (Aux.leastNumber A) nextVar (Proof.conjRight E))
  have obj := (Proof.conjLeft (Env.extendEq (Δ := Δ) true w j)).symmEq
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse (receiverShape A))) (.conjIntro
    ((Proof.conjLeft E).eqTrans (receiverLink A w j))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) obj (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

end Minimum.NestedAnswer

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
