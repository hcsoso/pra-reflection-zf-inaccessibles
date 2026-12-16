import TimeTravelZF.TripAgreementProofTreeDepthLedgerTreeRules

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

namespace Stay
variable {dst : Term n}

/-- Every original point is still present at its old coordinate. -/
def Prefix (s dst : Term n) := Extends (dots s) (dots dst)

def draw (N s x k : Term n) : Prefix s (output N s x k) := fun h => Birth.outputSlot _ _ _ h
def save (N s g t : Term n) : Prefix s (view t (Exit.page N s g)) :=
  fun h => (mapTwo Lists.lookup (Archive.points _ _) (.refl _)).eqTrans (Denials.atCut _ _ h)
def archive (s t u : Term n) : Prefix (view s u) (view t u) :=
  fun h => (mapTwo Lists.lookup ((Archive.points _ _).eqTrans (Archive.points _ _).symmEq)
    (.refl _)).eqTrans h
def restore (s a d u v j z : Term n) : Prefix (view s u) (result s a d u v j z) :=
  fun h => Denials.prefixSlot _ _ _ _ _ _
    ((mapTwo Lists.lookup (Archive.points _ _).symmEq (.refl _)).eqTrans h)

def bound (D : Prefix s dst) (pos : Proof Δ (validAt (count s) i)) :
    Proof Δ (validAt (count dst) i) := Grid.inside (D (Inputs.available pos))
def rel (D : Prefix s dst) (pos : Proof Δ (validAt (count s) i)) :
    Proof Δ (related s i dst i) :=
  coordinates (Inputs.available pos) (D (Inputs.available pos)) (.refl _) (.refl _)

def block (D : Prefix s dst) (h : Proof Δ (Block.valid labels s a k)) :
    Proof Δ (Block.valid labels dst a k) := by
  let i := Inputs.witness Block.test (.unary .succ k) (Block.config labels dst a)
  let P := Internal.lower (.unary .succ k) (.unary .succ i)
  have old := Block.read (PRA.under P h) (TreeScan.Inst.strip (x := k) (y := i) assumeEq)
  exact Inputs.certify (.impIntro (Block.give (.conjIntro (bound D (.conjLeft old))
    (moveTag (rel D (.conjLeft old)) (.conjRight old)))))

def subject (D : Prefix s dst) (h : Proof Δ (Subject.valid labels s i x k)) :
    Proof Δ (Subject.valid labels dst i x k) := by
  have path := Proof.conjLeft h
  have pos := Proof.conjLeft (Proof.conjRight h)
  exact .conjIntro (.conjIntro (.conjLeft path) (.conjIntro (.conjLeft (.conjRight path))
    (block D (.conjRight (.conjRight path))))) (.conjIntro (bound D pos)
      (transitive (reverse (rel D pos)) (transitive (.conjRight (.conjRight h))
        (rel D (Chain.topLive path)))))

def member (D : Prefix s dst) (pos : Proof Δ (validAt (count s) j))
    (h : Proof Δ (Member.valid labels s i j x)) : Proof Δ (Member.valid labels dst i j x) := by
  have e := rel D pos
  exact .conjIntro (moveEdge e (.conjLeft h))
    (Member.map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e))
      (.conjRight h) (fun p => .conjIntro (.conjLeft p) (subject D (.conjRight p))))

def synced (labels s : Term n) := Formula.conj (.eq (size labels) (Support.clock s)) (Color.Picture.all s)

def entry (D : Prefix s dst) (E : Extends labels next) (sync : Proof Δ (synced labels s))
    (h : Proof Δ (Facts.entry labels s w f x)) : Proof Δ (Facts.entry next dst w f x) := by
  have prior := Proof.conjRight h
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft h)) assumeEq
    have l := Proof.conjLeft p
    have r := Proof.conjLeft (Proof.conjRight p)
    exact Facts.transportEq (rel D l) (rel D r) (bound D l) (bound D r) p
  · let P := Formula.eq (hd f) (.numeral 1)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft prior)) assumeEq
    have pos := Proof.conjLeft p
    have ready := PRA.under P sync
    have lt := nameBound (Proof.conjLeft ready) (Proof.conjRight ready) pos
    exact .conjIntro (bound D pos) (member D pos (Member.extend E lt (.conjRight p)))
  · let P := Formula.eq (hd f) (.numeral 3)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior))) assumeEq
    exact .conjIntro (bound D (.conjLeft p))
      ((Proof.conjLeft (rel D (.conjLeft p))).symmEq.eqTrans (.conjRight p))
  · let P := Formula.eq (hd f) (.numeral 4)
    have p := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))) assumeEq
    exact .conjIntro (bound D (.conjLeft p))
      (moveTag (rel D (.conjLeft p)) (extendTag E (.conjRight p)))
  · exact subject D (Subject.extend E (.impElim
      (PRA.under _ (.conjRight (.conjRight (.conjRight prior)))) assumeEq))

end Stay
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
