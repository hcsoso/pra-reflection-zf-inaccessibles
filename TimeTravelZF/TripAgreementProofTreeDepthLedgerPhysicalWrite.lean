import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalSaved

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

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

namespace PhysicalSaved
variable {orig : Term n}
open Path.Copy (L)

def assign (slot : Proof Δ (Travel.slot trees k cs))
    (h : Proof Δ (Physical.aligned (view s u) ctx xs cs)) :
    Proof Δ (condition s trees k u ctx xs) := by
  have d := (Inputs.value slot).symmEq
  exact .conjIntro (slot.eqTrans (mapOne .succ d)) (Pages.changePackets d h)

def preserve (cs : Term n) (h : Proof Δ (Entries.valid inspect (config s trees) x)) :
    Proof Δ (Entries.valid inspect (config s (snoc trees cs)) x) := by
  have e := Support.Check.unpackRow (Δ := Δ) x
  have prior := decode ((mapTwo inspect e (.refl (config s trees))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode (assign (Birth.keep cs (.conjLeft prior)) (.conjRight prior)))

def append (orig j v pc l w ann refs : Term n) (old : Proof Δ (valid s log trees))
    (live : Proof Δ (Physical.aligned (view s u) ctx xs cs)) :
    Proof Δ (valid s (snoc log (Mixed.item (size log) orig j v pc l w u ctx xs ann refs))
      (snoc trees cs)) := by
  have B := Proof.conjLeft old
  have cert := (mapTwo Lists.lookup (.refl (snoc trees cs)) B).eqTrans (Birth.last trees cs)
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ B).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => preserve cs h)) (encode (assign cert live)))

def fetch (old : Proof Δ (valid s log trees)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (Physical.aligned (view s (Annotation.page t)) (Links.context r)
      (Annotation.deps t) (Env.get trees (Links.number r))) := by
  have h := Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit))
  exact .conjRight (decode (k := Links.number r) (orig := sourceF r) (j := origin t)
    (v := Annotation.pivot t) (pc := counter t) (l := Annotation.left t) (ann := notes r)
    (refs := children r) (w := Annotation.frame t) (u := Annotation.page t) h)

def translate (t : Term n)
    (tree : Proof Δ (Guard.condition N p s log stack trees k w u ctx xs))
    (checked : Proof Δ (condition s trees k u ctx xs)) :
    Proof Δ (condition t trees k u ctx xs) :=
  .conjIntro (.conjLeft checked) (PhysicalRows.archive t
    (.conjLeft (.conjRight (.conjRight tree))) (.conjRight checked))

def evolve (t : Term n)
    (guard : Proof Δ (Guard.valid N p s log stack trees)) (old : Proof Δ (valid s log trees)) :
    Proof Δ (valid t log trees) := by
  let i := Inputs.witness (Entries.step inspect) (size log) (pair log (config t trees))
  let P := inRange log i
  have pos := Inputs.available (Δ := P :: Δ) (g := log) (i := i) assumeEq
  have e := Support.Check.unpackRow (Δ := P :: Δ) (Env.get log i)
  have A := Entries.get (PRA.under P (Proof.conjRight (Proof.conjRight guard))) pos
  have B := Entries.get (PRA.under P (Proof.conjRight old)) pos
  have a := Guard.decode ((mapTwo Guard.inspect e (.refl (Store.config N p s log stack trees))).eqTrans A)
  have b := decode ((mapTwo inspect e (.refl (config s trees))).eqTrans B)
  exact .conjIntro (.conjLeft old) (Entries.build (.impIntro
    ((mapTwo inspect e.symmEq (.refl _)).eqTrans
      (encode (translate t a b)))))

end PhysicalSaved
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
