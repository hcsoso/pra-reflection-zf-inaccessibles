import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealSaved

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

namespace Seal.ArchiveCheck
variable {tape bound more limit : Term n}

variable {orig : Term n}
open Path.Copy (L)

def translate (E : Extends (rise labels) (rise next))
    (T : Extends (rise tape) (rise more)) (lt : Proof Δ (Internal.lower limit bound))
    (pages : Extends (fst s) (fst t))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (tree : Proof Δ (Guard.condition N p s log stack trees k w u ctx xs))
    (facts : Proof Δ (Saved.condition labels s trees k u ctx xs))
    (checked : Proof Δ (condition labels tape bound s trees k u ctx xs)) :
    Proof Δ (condition next more limit t trees k u ctx xs) := by
  have hit := Proof.conjLeft (Proof.conjRight checked)
  have src := Proof.conjLeft (Proof.conjRight (Proof.conjRight tree))
  refine .conjIntro (.conjLeft checked) (.conjIntro (Color.slotMem (pages (Reindex.search hit)))
    (Keep.rows ?_ E ?_ T lt src (Stay.saved sync board hit) (.conjRight (.conjRight facts))
      (.conjRight (.conjRight checked))))
  · rw [Cert.riseView,Cert.riseView]
    exact Stay.archive _ _ _
  · rw [Cert.riseView,Cert.riseView]
    exact Track.Batch.sameView _ _ _

def evolve (E : Extends (rise labels) (rise next))
    (T : Extends (rise tape) (rise more)) (lt : Proof Δ (Internal.lower limit bound)) (pages : Extends (fst s) (fst t))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (Guard.valid N p s log stack trees)) (facts : Proof Δ (Saved.valid labels s log trees))
    (old : Proof Δ (valid labels tape bound s log trees)) :
    Proof Δ (valid next more limit t log trees) := by
  let i := Inputs.witness (Entries.step inspect) (size log) (pair log (config next more limit t trees))
  let P := inRange log i
  have pos := Inputs.available (Δ := P :: Δ) (g := log) (i := i) assumeEq
  have e := Support.Check.unpackRow (Δ := P :: Δ) (Env.get log i)
  have A := Entries.get (PRA.under P (Proof.conjRight (Proof.conjRight guard))) pos
  have B := Entries.get (PRA.under P (Proof.conjRight old)) pos
  have a := Guard.decode ((mapTwo Guard.inspect e (.refl (Store.config N p s log stack trees))).eqTrans A)
  have C := Entries.get (PRA.under P (Proof.conjRight facts)) pos
  have c := Saved.decode ((mapTwo Saved.inspect e (.refl (Saved.config labels s trees))).eqTrans C)
  have b := decode ((mapTwo inspect e (.refl (config labels tape bound s trees))).eqTrans B)
  exact .conjIntro (.conjLeft old) (Entries.build (.impIntro
    ((mapTwo inspect e.symmEq (.refl _)).eqTrans
      (encode (translate E T (PRA.under P lt) pages (PRA.under P sync) (PRA.under P board) a c b)))))

def draw (x k : Term n) (E : Extends (rise labels) (rise next))
    (T : Extends (rise tape) (rise more)) (lt : Proof Δ (Internal.lower limit bound))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (Guard.valid N p s log stack trees)) (facts : Proof Δ (Saved.valid labels s log trees))
    (old : Proof Δ (valid labels tape bound s log trees)) :
    Proof Δ (valid next more limit (output N s x k) log trees) :=
  evolve E T lt (fun h => Birth.outputPage _ _ _ h) sync board guard facts old

def trip (a d u v j z : Term n)
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (guard : Proof Δ (Guard.valid N p s log stack trees)) (facts : Proof Δ (Saved.valid labels s log trees))
    (old : Proof Δ (valid labels tape bound s log trees)) :
    Proof Δ (valid labels tape bound (result s a d u v j z) log trees) :=
  evolve (fun h => h) (fun h => h) (fitOfGap (addZero _)) (fun h => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans h)
    sync board guard facts old


end Seal.ArchiveCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
