import TimeTravelZF.BoundaryTableBuild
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

open ObjectWalk
open ProofTree.Context (equalEnv)
open Track.Batch (packet)

def reverseEdge (h : Proof Δ (agrees s x y)) : Proof Δ (agrees s y x) :=
  .conjIntro (.conjLeft (.conjRight h)) (.conjIntro (.conjLeft h)
    (.conjIntro (.conjRight (.conjRight (.conjRight h))) (.conjLeft (.conjRight (.conjRight h)))))

def reverseRows (h : Proof Δ (Rows.done s g x y)) : Proof Δ (Rows.done s g y x) := by
  refine Inputs.build (.conjLeft (.conjRight h)) (.conjLeft h) (.impIntro ?_)
  exact Rows.encode (reverseEdge (Rows.decode (Inputs.atRow (PRA.under _ h) assumeEq)))

def callerEnv (eq : Proof Δ (equalEnv w y))
    (old : Proof Δ (caller N table s log f x t r v m g y (Env.obj y))) :
    Proof Δ (caller N table s log f x t r v m g w (Env.obj w)) := by
  have B := Proof.conjRight old
  have C := Proof.conjRight B
  have V := Proof.conjRight C
  have e := Proof.conjLeft eq
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft B)
    (.conjIntro ((Proof.conjLeft C).eqTrans
      (Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq (.refl _)))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) e (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one))
          (.conjRight V)))))


def receive (data : Proof Δ (holds N table s log f x t r w m))
    (width : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (rows : Proof Δ (Rows.done s (Env.obj w) m (Env.obj w)))
    (env : Proof Δ (equalEnv y w)) :
    Proof Δ (caller N table s log f x t r w m f y (Env.obj y)) := by
  have ready := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  have mask := (Proof.conjRight ready).eqTrans (DiagonalRead.canonical (Env.obj w))
  exact callerEnv env (.conjIntro data (.conjIntro (Links.formulaEq (.refl _))
    (.conjIntro (.refl _) (DiagonalRead.recover rows
      (Pass.bindings mask (DiagonalRead.canonical _) (DiagonalRead.read width))))))

def receiveLeaf (data : Proof Δ (holds N table s log f x t r w m))
    (width : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) f))
    (delivered : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) m))
    (env : Proof Δ (equalEnv y w)) :
    Proof Δ (ProofTree.Parametric.valid testAt N table s log y (neg f) x (leaf f x y (packet t r m))) :=
  leafProof (receive data width (reverseRows delivered) env)

end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
