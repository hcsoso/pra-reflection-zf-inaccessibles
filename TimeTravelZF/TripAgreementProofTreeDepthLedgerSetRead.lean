import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetWrite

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

open Support.Check.Origin (Side Answer complete)
open Support.Check.Scope (bodyOf argsOf selection)

def selected (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (pointsTo log (size log) (sourceF r) t r) := by
  have call := Track.fromPending (selectedCall (Proof.conjRight (Proof.conjLeft old)) denied)
  have hit := Proof.conjLeft (Track.useCaller call)
  exact .conjIntro (.conjLeft hit) (.conjIntro (.conjLeft (.conjRight hit)) (Links.formulaEq (.refl _)))

structure Read (Δ : List (Formula n)) (N s labels f t r : Term n) where
  shape : Proof Δ (Support.Check.Scope.shape (Annotation.frame t))
  hit : Proof Δ (compatible f (sourceF r))
  empty : Proof Δ (Support.Check.Origin.emptyData (Links.context r) (Annotation.deps t) (notes r) (children r))
  fact : Proof Δ (Support.Check.Origin.fact N labels (sourceF r) (which (Annotation.frame t))
    (bodyOf (Annotation.frame t)) (argsOf (Annotation.frame t)) (Exit.key (Annotation.frame t)))
  pages : Proof Δ (Support.Check.condition N (fst s) (Annotation.page t)
    (Annotation.left t) (Annotation.frame t))
  zero : Proof Δ (.eq (Annotation.left t) .zero)

def fetch (old : Proof Δ (valid N s labels log)) (hit : Proof Δ (pointsTo log k f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero)) (yes : Proof Δ (applies (Links.target t r))) :
    Read Δ N s labels f t r := by
  have loc := Proof.conjLeft (Proof.conjRight hit)
  have page := read (Entries.get (Proof.conjLeft old) loc) yes
  have src := read (Entries.get (Proof.conjRight old) loc) yes
  have row := Proof.impElim (Support.Check.Origin.decode (k := Links.number r)
    (j := origin t) (v := Annotation.pivot t) (pc := counter t) (u := Annotation.page t)
    (f := sourceF r) (l := Annotation.left t) (w := Annotation.frame t) (ctx := Links.context r)
    (xs := Annotation.deps t) (a := notes r) (refs := children r) src) addr
  exact ⟨shape yes,.conjRight (.conjRight hit),.conjLeft row,.conjRight row,
    Support.Check.decode page,addr⟩

namespace Read
variable (D : Read Δ N s labels f t r)
include D

def under (P : Formula n) : Read (P :: Δ) N s labels f t r :=
  ⟨PRA.under P D.shape,PRA.under P D.hit,PRA.under P D.empty,PRA.under P D.fact,
    PRA.under P D.pages,PRA.under P D.zero⟩

def answer (eq : Proof Δ (.eq (sourceF r) h))
    (credit : Proof Δ (Internal.lower N (Support.Check.Origin.charge c)))
    (ret : Support.Check.Returned Δ N s t b) : Answer Δ N s f t r h c b :=
  ⟨D.shape,D.empty,eq,Links.join D.hit (Links.formulaEq eq),
    replaceBound (.refl _) (mapOne .succ (mapOne gradeCode eq)) (.conjLeft D.fact),credit,ret⟩

def left (tag : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 3))) :
    Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight D.fact)) tag
  have page := Proof.impElim D.pages D.zero
  exact ⟨D.answer (.conjLeft h) (.conjLeft (.conjRight h))
    (Support.Check.returned (.impElim (.conjLeft page) tag)),.conjRight (.conjRight h)⟩

def right (tag : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 4))) :
    Side Δ N s labels f t r (rightHole (bodyOf (Annotation.frame t))) := by
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight D.fact))) tag
  have page := Proof.impElim D.pages D.zero
  exact ⟨D.answer (.conjLeft h) (.conjLeft (.conjRight h))
    (Support.Check.returned (.impElim (.conjLeft (.conjRight page)) tag)),.conjRight (.conjRight h)⟩

def collection (tag : Proof Δ (.eq (which (Annotation.frame t)) (.numeral 5))) :
    let w := Annotation.frame t
    let arg := bodyOf w
    Answer Δ N s f t r (colHole (fst arg) (snd arg)) (snd arg) .one ×
      Proof Δ (Travel.slot (argsOf w) (fst arg) (Support.Check.chosen w)) := by
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight D.fact))) tag
  have page := Proof.impElim D.pages D.zero
  exact ⟨D.answer (.conjLeft h) (.conjRight h)
    (Support.Check.returned (.impElim (.conjRight (.conjRight page)) tag)),selection D.shape tag⟩

end Read
end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
