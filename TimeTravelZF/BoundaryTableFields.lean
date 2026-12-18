import TimeTravelZF.BoundaryTableSchema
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

open Track.Batch (terms fieldsAt baseAt noteAt refAt images)
def testAt : Program 2 := .comp (Test.code pattern) fieldsAt

def unpacked (N p s log y q d x z : Term n) :=
  condition N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
    (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def L {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def R {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)

set_option maxHeartbeats 1200000 in
def fieldsEq (N p s log y q d x z : Term n) :
    Proof Δ (.eq (.binary testAt (pair d (pair x z)) (baseAt N p s log y q))
      (.app (Test.code pattern) (terms N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
        (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)))) := by
  let ys := Inputs.args (baseAt N p s log y q) d x z
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair d (pair x z))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (baseAt N p s log y q)) := .equation (.proj 1 ys)
  have b1 := R base
  have b2 := R b1
  have b3 := R b2
  have b4 := R b3
  have form := unaryComp .pred _ ys (L data)
  have info := R data
  have pkt := R info
  have rest := right pkt
  have refP := left rest
  have noteP := left pkt
  refine Proof.replaceArgs (f := Test.code pattern) (xs := argumentTerms ys fieldsAt)
    (ys := terms N p s log y q (hd d) x (noteAt z) (refAt z) (images z)
      (sourceF (refAt z)) (Annotation.frame (noteAt z)) (tl d)) (.equation (.comp _ fieldsAt ys)) ?_
  exact consEq (L base) (consEq (L b1) (consEq (L b2) (consEq (L b3) (consEq (L b4) (consEq (R b4) (consEq (left form) (consEq (L info) (consEq (left pkt) (consEq (left rest) (consEq (right rest) (consEq (left (right refP)) (consEq (left (right (right (right (right (right (right (right (right (right noteP)))))))))) (consEq (right form) (fun i => Fin.elim0 i))))))))))))))

def give (ok : Proof Δ (unpacked N p s log y q d x z)) :
    Proof Δ (Inputs.row testAt (baseAt N p s log y q) d x z) := by
  unfold unpacked at ok
  rw [← instantiate] at ok
  exact (fieldsEq _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ freePattern).give ok)

def take (ok : Proof Δ (Inputs.row testAt (baseAt N p s log y q) d x z)) :
    Proof Δ (unpacked N p s log y q d x z) := by
  have h := (Test.correct _ freePattern).take ((fieldsEq _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
  rw [instantiate] at h
  exact h

theorem unpackedZF (N p s log y q d x z : Term n) :
    unpacked N (Reindex.tableAt p) s log y q d x z =
      Track.Batch.unpacked N p s log y q d x z := rfl

def fromZF (old : Proof Δ (Inputs.row Track.Batch.testAt (baseAt N p s log y q) d x z)) :
    Proof Δ (Inputs.row testAt (baseAt N (Reindex.tableAt p) s log y q) d x z) :=
  give (Track.Batch.take old)

def toZF (old : Proof Δ (Inputs.row testAt (baseAt N (Reindex.tableAt p) s log y q) d x z)) :
    Proof Δ (Inputs.row Track.Batch.testAt (baseAt N p s log y q) d x z) :=
  Track.Batch.give (take old)
end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
