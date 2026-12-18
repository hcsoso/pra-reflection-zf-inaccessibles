import TimeTravelZF.BoundaryTableNestedShelfReturn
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

def selectedKey (ctx cs f : Term n) := Cert.pointer (Inputs.pick ctx cs (Exit.neg f))
def note (z : Term n) := noteAt (fst z)
def source (z : Term n) := sourceF (refAt (fst z))
def saved (z : Term n) := fst (fst (snd z))
def levelAt (z : Term n) := fst (snd (fst (snd z)))
def first (z : Term n) := snd (snd (fst (snd z)))
def second (z : Term n) := fst (fst (snd (snd z)))
def amountAt (z : Term n) := snd (fst (snd (snd z)))
def historyA (z : Term n) := fst (snd (snd (snd z)))
def historyB (z : Term n) := snd (snd (snd (snd z)))

def trip (N z : Term n) :=
  ChoiceBatch.pasteData N (markDot (note z)) (Annotation.origin (note z)) (levelAt z)
    (first z) (second z) (amountAt z) (historyA z) (historyB z)

def result (k : Nat) (driver : Program 3) (g i table z : Term n) :=
  delivered k driver g i table (source z) (note z) (Annotation.frame (note z)) (images (fst z))
    (saved z) (levelAt z) (first z) (second z) (amountAt z) (historyA z) (historyB z)

def booked (k : Nat) (driver : Program 3) (g i table log ctx xs cs f : Term n) :=
  let z := selectedKey ctx cs f
  armed k driver g i table log (source z) (Inputs.pick ctx xs (Exit.neg f))
    (note z) (refAt (fst z)) (Annotation.frame (note z)) (images (fst z))
    (saved z) (levelAt z) (first z) (second z) (amountAt z) (historyA z) (historyB z)

def active (k : Nat) (driver : Program 3) (g i table log bound y ctx xs cs : Term n) :=
  let src := here k driver g i
  valid k (header g).budget table src.log src.board log bound y ctx xs cs

def book (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))) :
    let z := selectedKey ctx cs f
    Proof Δ (.conj (booked k driver g i table log ctx xs cs f)
      (.conj (.eq (second z) (.unary .succ (first z)))
        (.eq (Denials.rank (source z)) (Denials.rank f)))) := by
  have ticket := Proof.conjRight (fromContext old deny)
  have tail := Proof.conjRight (Proof.conjRight ticket)
  have cmp := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ticket))
  have page := Proof.conjRight tail
  exact .conjIntro (PhysicalBook.Resume.ordinary (.conjIntro (.conjLeft page)
    (.conjIntro (.conjLeft (.conjRight page)) (ordinaryPin (.conjRight (.conjRight page)) nz))) nz)
    (.conjIntro (.conjLeft tail) (.conjRight cmp))

def copied (k : Nat) (driver : Program 3) (g i table log bound ctx cs f : Term n) :=
  let z := selectedKey ctx cs f
  let N := (header g).budget
  let dst := here k driver g (.unary .succ i)
  let arg := Inputs.pick ctx cs f
  Right.ready k N table dst.log dst.board log bound (saved z) (owner arg) f
    (Right.run k (saved z) (trip N z) arg)

def selectedSurplus (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    let z := selectedKey ctx cs f
    Proof Δ (Internal.lower (amountAt z) (.unary .succ (required (source z)))) :=
  surplus (.conjLeft (select old deny))

def strictCap (N z : Term n) (paid : Proof Δ (Internal.lower (amountAt z) (.unary .succ L))) :
    Proof Δ (Internal.lower (Merge.cap (trip N z)) L) := by
  have eq : Proof Δ (.eq (Merge.cap (trip N z)) (.unary .pred (amountAt z))) :=
    mapOne .pred (paidFields _ _ _ _ (Reserve.amount _ _ _ _))
  exact replaceBound eq.symmEq (.refl _) (prevAllowance paid)

def clash (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i)
      (request (note (selectedKey ctx cs f)) (source (selectedKey ctx cs f)))))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f))) :
    let z := selectedKey ctx cs f
    Proof Δ (.conj (result k driver g i table z)
      (copied k driver g i table log bound ctx cs f)) := by
  have setup := book old deny nz
  have eq := Proof.conjRight (Proof.conjRight setup)
  have done := fire (Proof.conjLeft setup) checked now cmd (replaceBound (.refl _) eq.symmEq le)
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft done))
  have cap := replaceBound (.refl _) (mapOne .succ eq)
    (strictCap (header g).budget _ (selectedSurplus old deny))
  exact .conjIntro done (.conjRight (liveFromContext (.conjLeft receipt) old hit cap))

end Shelf
end Nested

end TableCopy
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
