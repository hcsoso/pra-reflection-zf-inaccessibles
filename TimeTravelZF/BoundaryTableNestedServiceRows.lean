import TimeTravelZF.BoundaryTableNestedBooks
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

variable {shelf : Term n}
namespace Service

/-- The physical part of a return does not inspect the subtree field.
In particular it does not require a placement certificate for code zero. -/
def atPage (k : Nat) (driver : Program 3) (g i table log f x t r w m : Term n) :=
  let row := here k driver g i
  ByTable.holds (header g).budget table (snapshot k row.log row.board) log f x t r w m

def identifyPage (old : Proof Δ (atPage k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D)) :
    Proof Δ (.conj (.eq (Annotation.page t) (Prefix.Check.body k u))
      (.conj (.eq (Travel.history (keyData t)) C) (Internal.lower c (required f)))) := by
  have link := ChoiceBatch.unpack reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight val)))
  have key := (Inputs.value live.live.key).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.key))
  have mark := (Inputs.value live.live.mark).symmEq.eqTrans
    (Inputs.value (readRoof (Prefix.Check.dotsEq _ _ _) link.marker))
  have stamp := (mapOne .leftCode (mapOne .rightCode mark)).eqTrans (timeEq _ _ _)
  have page := (Inputs.value live.page).symmEq.eqTrans (Inputs.value
    ((mapTwo Lists.lookup (.refl _) stamp).eqTrans (pageSlot k _ link.past)))
  exact .conjIntro page (.conjIntro (rightField (rightField (rightField key)))
    (replaceBound (leftField (rightField (rightField key))) (.refl _) live.creditBound))

def returnSlot (old : Proof Δ (atPage k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (done : Proof Δ (OrdinaryCall.receipt k driver g i t u l A B c C D F))
    (lt : Proof Δ (Inputs.inRange (Env.obj w) j)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (Travel.Agreement.agrees (snapshot k dst.log dst.board)
      (Env.get (Env.obj w) j) (Merge.image k u (Env.get m j))) := by
  let src := here k driver g i
  let dst := here k driver g (.unary .succ i)
  let q := ChoiceBatch.pasteData (header g).budget (markDot t) (Annotation.origin t) l A B c C D
  have id := identifyPage old reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight (Proof.conjRight val)))
  have ready := Proof.conjRight (.conjRight (.conjRight (.conjRight old)))
  have rows := Proof.conjLeft ready
  have selected := Rows.selected (Proof.conjRight rows) lt
  have slot := (mapTwo Lists.lookup (Proof.conjLeft (Proof.conjRight id)).symmEq (.refl _)).eqTrans selected
  have earlier := replaceBound live.live.shape.length (.refl _) (Grid.inside selected)
  have data := Rows.read (Proof.conjLeft rows) lt
  have bounds := Proof.conjRight (.conjRight data)
  have len := (mapOne Lists.size (mapOne .leftCode (Proof.conjLeft id))).eqTrans
    (pageSize (pairFields.left _ _))
  have left := replaceBound len (.refl _) (Proof.conjLeft bounds)
  have right := replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _)
    (Proof.conjLeft (.conjRight (.conjRight bounds)))
  have edge := ChoiceBatch.parameter done earlier left right slot
  have out := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjLeft done)))))
  have hit := changeMem (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode out.symmEq))) edge
  exact changeAgreement (Paste.viewEq k (.refl dst.log) out)
    (joinedAgreement (q := q) _ left right hit)

def returnRows (old : Proof Δ (atPage k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (done : Proof Δ (OrdinaryCall.receipt k driver g i t u l A B c C D F)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (Rows.done (snapshot k dst.log dst.board) (Env.obj w) (Env.obj w) (translated k u m)) := by
  have ready := Proof.conjRight (.conjRight (.conjRight (.conjRight old)))
  have pending := Proof.conjLeft (Proof.conjLeft ready)
  have len := Proof.conjLeft (.conjRight pending)
  have moved := (View.mappedSize (Δ := Δ) (Machine.Trip.shift k) m (Merge.count u)).eqTrans len
  refine Inputs.build (.refl _) moved (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _)
    (Inputs.value (savedSlot k u (Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) assumeEq)))).symmEq
    (Rows.encode (returnSlot (PRA.under _ old) (PRA.under _ reg) (PRA.under _ done) assumeEq))


end Service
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
