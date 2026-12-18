import TimeTravelZF.BoundarySupplyCoexist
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


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)


def registration (k : Nat) (driver : Program 3) (g i t u l A B c C D : Term n) :=
  ChoiceBatch.active k driver g i (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D

def request (t f : Term n) :=
  askTrip (keyDot t) (markDot t) (markDot t) (Annotation.origin t) (Denials.rank f)

def receipt (k : Nat) (driver : Program 3) (g i t u l A B c C D f : Term n) :=
  ChoiceBatch.returnedAt k driver g i (keyDot t) (markDot t) u (Annotation.origin t)
    l A B c C D (Denials.rank f)

/-- Slots on the projected board and its archive determine the physical
key history and the exact page whose controls will be restored. -/
def identify (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D)) :
    Proof Δ (.conj (.eq (Annotation.page t) (Prefix.Check.body k u))
      (.conj (.eq (Travel.history (keyData t)) C) (Internal.lower c (required f)))) := by
  have link := ChoiceBatch.unpack reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight val))
  have key := (Inputs.value live.live.key).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.key))
  have mark := (Inputs.value live.live.mark).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.marker))
  have stamp := (mapOne .leftCode (mapOne .rightCode mark)).eqTrans (timeEq _ _ _)
  have page := (Inputs.value live.page).symmEq.eqTrans (Inputs.value
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k _ link.past)))
  exact .conjIntro page (.conjIntro (rightField (rightField (rightField key)))
    (replaceBound (leftField (rightField (rightField key))) (.refl _) live.creditBound))

def resumed (k : Nat) (driver : Program 3) (g i table t u l A B c C D f : Term n) :=
  let next := Term.unary .succ i
  let dst := here k driver g next
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) next g)
    (.conj (receipt k driver g i t u l A B c C D f)
    (.conj (Placement.part table (.unary .succ (counter t)) (Annotation.left t))
      (SourceBudget.funds (header g).budget dst.board (Annotation.left t))))

def resume (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request t f)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f)))
    (pin : Proof Δ (.eq (Command.pointer u) .zero)) :
    Proof Δ (resumed k driver g i table t u l A B c C D f) := by
  have id := identify old reg
  have done := ChoiceBatch.call now cmd reg (.conjRight (.conjRight id)) le
  have pass := (Inputs.yes (giveGuard (Proof.conjLeft (.conjLeft done)))).eqTrans checked
  have row := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have addr := Proof.conjRight (.conjRight row)
  have room := Proof.conjRight (.conjRight addr)
  have ctl := Proof.conjLeft (.conjRight done)
  have fuel := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (Proof.conjLeft id)))).eqTrans
    ((pageFuel k u).eqTrans (mapOne .leftCode ctl.symmEq))
  exact .conjIntro pass (.conjIntro done (.conjIntro (.conjLeft addr)
    (.conjIntro (.conjIntro ((mapOne .rightCode ctl).eqTrans pin)
      (replaceBound fuel (reserveEq _) (.conjLeft room))) (.conjRight room))))

end OrdinaryCall
end Birth
end Opening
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
