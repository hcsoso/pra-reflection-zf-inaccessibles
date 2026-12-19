import TimeTravelZF.BoundaryTIProvenanceHandoff
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}

/-- Only the numerical tape is read by an arithmetic body. The saved
annotation and its physical image list remain unchanged. -/
def numerical (w : Term n) :=
  Env.packed .zero .zero .zero (Travel.pair .zero (Env.nums w))

def resetRequest (h : Proof Δ (request G x c w xs A)) :
    Proof Δ (request G x c (numerical w) xs A) := by
  have eq := Env.unpack (Δ := Δ) (.refl (numerical w))
  have call := Proof.conjLeft h
  have recov := Proof.conjLeft call
  have old := Proof.conjLeft recov
  have shape := Proof.conjLeft (Proof.conjRight old)
  have code := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have newCode := code.eqTrans (mapTwo (Partial.Walk.run true) (.refl _) (Proof.conjRight eq).symmEq)
  have matchesOld := decode (Proof.conjLeft (Proof.conjRight h))
  have matchesNew : Matches Δ (numerical w) Signed.Term.var xs A.arity :=
    fun j hj => (mapTwo getDefault (.conjRight eq) (.refl (.numeral j))).eqTrans (matchesOld j hj)
  exact .conjIntro (.conjIntro (.conjIntro (.conjIntro (.conjLeft old)
    (.conjIntro shape (.conjIntro newCode (NumericBridge.objectFree shape))))
    (.conjRight recov)) (.conjRight call))
    (.conjIntro (encode matchesNew) (.conjRight (.conjRight h)))

def fundedPair (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g : Term n) :=
  Formula.conj (intact test T g)
    (.conj (Internal.lower G.budget (.numeral (Tower.grade T+2)))
      (.conj (D.ready G) (Internal.lower D.key .one)))

def serve (labels : Term n) (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (stock : Proof Δ (fundedPair test T G D g))
    (req : Proof Δ (request (G.update g) x c w xs A)) :
    Proof Δ (handoff test T G D g labels x c (numerical w) xs i A) := by
  have eq := Env.unpack (Δ := Δ) (.refl (numerical w))
  have facts := Proof.conjRight stock
  have ok := Env.liveMap (Proof.conjLeft eq) (Env.emptyLive (Proof.conjRight (Proof.conjRight facts)))
  exact deliver labels pos scope (.conjIntro (.conjLeft stock)
    (.conjIntro (.conjLeft facts) (.conjIntro (.conjLeft (.conjRight facts)) ok))) (resetRequest req)

end TimeTravelZF.Inaccessible.Induction.Provenance
