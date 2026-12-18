import TimeTravelZF.BoundarySupplyLink

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


def note (receiver : Term n) := noteAt (Cert.pointer receiver)
def source (receiver : Term n) := sourceF (refAt (Cert.pointer receiver))
def firstDot (receiver : Term n) := Annotation.keyDot (note receiver)
def secondDot (receiver : Term n) := Annotation.markDot (note receiver)
def original (receiver : Term n) := Annotation.origin (note receiver)
def target (receiver : Term n) :=
  addr (firstDot receiver) (secondDot receiver) (secondDot receiver) (original receiver)

def registered (k : Nat) (N p b receiver u l A B c C D : Term n) :=
  ChoiceBatch.linked k N p b (firstDot receiver) (secondDot receiver) u (original receiver)
    l A B c C D

def funded (old : Proof Δ (Context.usable N q (snapshot k p b) log w (tagTerm 8 f) y receiver))
    (reg : Proof Δ (registered k N p b receiver u l A B c C D)) :
    Proof Δ (Internal.lower c (Funding.required (source receiver))) := by
  have link := ChoiceBatch.unpack reg
  have ticket := Proof.conjLeft (Proof.conjLeft (Context.call old))
  have pending := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  have live := Denials.unpack (Proof.conjLeft pending)
  have e := (Inputs.value live.live.key).symmEq.eqTrans
    ((Projection.pointOf (Prefix.Check.dotsEq (archive k p) k b) link.bound).eqTrans
      ((Projection.hasDot link.key).eqTrans (pairFields.right _ _)))
  have credit := leftField (rightField (rightField e))
  exact replaceBound credit (.refl _) live.creditBound

def successful (k : Nat) (N p b receiver u l A B c C D : Term n) :=
  let key := dot l .one A c C
  let marker := dot l .one B c D
  let pivot := dot l .one A N (indices (original receiver))
  Formula.eq (.ternary (Machine.travelCode k) N (pair p b) (target receiver))
    (.unary .succ (pair p (Return.copied k b key marker u pivot
      (original receiver) (secondDot receiver))))

def go (reg : Proof Δ (registered k N p b receiver u l A B c C D))
    (funds : Proof Δ (Internal.lower c (Funding.required (source receiver)))) :
    Proof Δ (successful k N p b receiver u l A B c C D) :=
  Return.execute ((ChoiceBatch.unpack reg).guards
    (positiveOf (extendBound funds (Denials.positive _))))

def receipt (k : Nat) (policy : Program 3) (g i receiver u l A B c C D : Term n) :=
  let dst := now k policy g (.unary .succ i)
  let N := (header g).budget
  Formula.conj (registered k N dst.log dst.board receiver u l A B c C D)
    (.conj (Internal.lower c (Funding.required (source receiver)))
      (successful k N dst.log dst.board receiver u l A B c C D))

def selected (h : Proof Δ (result k policy g i L w a b j z log))
    (usable : let src := now k policy g i
              Proof Δ (Context.usable (header g).budget (snd (snd g)) (snapshot k src.log src.board)
                log w (tagTerm 8 f) y receiver))
    (reg : let src := now k policy g i
           Proof Δ (registered k (header g).budget src.log src.board receiver u l A B c C D)) :
    Proof Δ (receipt k policy g i receiver u l A B c C D) := by
  have funds := funded usable reg
  have seen := afterSupply h reg
  exact .conjIntro seen (.conjIntro funds (go seen funds))

def word (k : Nat) (src : Row n) (receiver H : Term n) :=
  ordinary (issueTravel k src.log src.board (target receiver) H)

def permit (ok : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (cmd : Proof Δ (.eq (action k policy g (.unary .succ i))
      (word k (now k policy g (.unary .succ i)) receiver H)))
    (room : Proof Δ (Internal.lower (Funding.required (source receiver)) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (now k policy g (.unary .succ i)).grade H)) :
    Proof Δ (enabled k policy g (.unary .succ i)) := by
  have bound := extendBound (Proof.conjLeft (Proof.conjRight ok)) room
  have pos := positiveOf (extendBound bound (incBound (fitOfGap (zeroAdd H))))
  have guards := (ChoiceBatch.unpack (Proof.conjLeft ok)).guards pos
  have enough := replaceBound (Reserve.amount l A c C).symmEq (.refl _) bound
  exact normalOK (.refl _) cmd
    (travelOK (travelEq (.refl _) (.refl _) guards) guards enough le)

end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
