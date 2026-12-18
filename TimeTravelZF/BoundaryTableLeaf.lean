import TimeTravelZF.BoundaryTableBridge
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid Travel.Agreement
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Cert.Vault.Special
open Vault.Correspondence (agreement)
open Exit Reindex Lowering Placement Funding Annotation
open Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (recordAt sourceTable)
variable {n : Nat} {Δ : List (Formula n)}
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
variable {log table ctx xs ann refs ms tag : Term n}

open Track.Batch (packet baseAt)
open ProofTree.Parametric (valid)
open ObjectWalk.DiagonalRead (accepts)
variable {cs : Term n}

def atBirth (data : Proof Δ (holds N table s log f x t r w (Env.obj w)))
    (width : Proof Δ (accepts (size (Env.obj w)) f)) :
    Proof Δ (caller N table s log f x t r w (Env.obj w) f w (Env.obj w)) := by
  have ready := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  have rows : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) (Env.obj w)) := by
    refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    exact Rows.encode (ObjectWalk.Mixed.reflexive (PRA.under _ ready) assumeEq)
  exact .conjIntro data (.conjIntro (Links.formulaEq (.refl _))
    (.conjIntro (.refl _) (ObjectWalk.DiagonalRead.useWidth rows width)))

def packetRow (ok : Proof Δ (caller N table s log f x t r w m g y q)) :
    Proof Δ (Inputs.row testAt (baseAt N table s log y q) (neg g) x (packet t r m)) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft ok))
  have src := Proof.conjLeft data
  have fr := Proof.conjLeft (Proof.conjRight data)
  have start : Proof Δ (condition N table s log y q (hd (neg g)) x t r m f w g) :=
    .impIntro (PRA.under _ ok)
  have args := transfer src.symmEq fr.symmEq (tailEq (.numeral 8) g).symmEq start
  have E := Proof.refl (Δ := Δ) (packet t r m)
  have et := (Annotation.head E).symmEq
  have er := (Annotation.head (Annotation.tail E)).symmEq
  have em := (Annotation.tail (Annotation.tail E)).symmEq
  exact give (transfer (mapOne .leftCode (mapOne .rightCode er)) (Track.Batch.frameEq et)
    (.refl _) (repack et er em args))

def leaf (f x y z : Term n) := node (Cert.header (neg f) x y z) .zero .zero

def leafProof (ok : Proof Δ (caller N table s log f x t r w m g y (Env.obj y))) :
    Proof Δ (valid testAt N table s log y (neg g) x (leaf g x y (packet t r m))) := by
  have other := ProofTree.Store.denialTag (Δ := Δ) g
  exact ProofTree.Parametric.make (.conjIntro (packetRow ok)
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft other)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight other))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight other))) assumeEq))))))

def extend (old : Proof Δ (checks N table s log y ctx xs cs))
    (new : Proof Δ (valid testAt N table s log y f x c)) :
    Proof Δ (checks N table s log y (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have e := (ProofTree.Parametric.ownerEq new).symmEq
  have b := mapOne bindings e
  exact Inputs.extend old (ProofTree.Parametric.Checked.give (.conjIntro
    (ProofTree.Parametric.relabel e (.refl _) (.refl _) new)
    (.conjIntro (mapOne .leftCode b) (mapOne .rightCode b))))
end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
