import TimeTravelZF.BoundaryTableChildProof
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

namespace Graded

/-- The auxiliary formula F supplies only the numerical grade. The saved
ticket and all logical data still refer to f. -/
def resume (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (credit₀ : Proof Δ (Internal.lower c (required F)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (OrdinaryCall.request t F)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F)))
    (pin : Proof Δ (.eq (Command.pointer u) .zero)) :
    Proof Δ (OrdinaryCall.resumed k driver g i table t u l A B c C D F) := by
  have id := identify old reg
  have done := ChoiceBatch.call now cmd reg credit₀ le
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

def returnSlot (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (done : Proof Δ (OrdinaryCall.receipt k driver g i t u l A B c C D F))
    (lt : Proof Δ (Inputs.inRange (Env.obj w) j)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (Travel.Agreement.agrees (snapshot k dst.log dst.board)
      (Env.get (Env.obj w) j) (Merge.image k u (Env.get m j))) := by
  let src := here k driver g i
  let dst := here k driver g (.unary .succ i)
  let q := ChoiceBatch.pasteData (header g).budget (markDot t) (Annotation.origin t) l A B c C D
  have id := identify old reg
  have val := Proof.conjRight (Proof.conjLeft old)
  have live := Denials.unpack (Proof.conjLeft (Proof.conjRight val))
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

def returnRows (old : Proof Δ (atStep k driver g i table log f x t r w m))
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

def fire (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (OrdinaryCall.request t F)))
    (credit₀ : Proof Δ (Internal.lower c (required F)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F))) :
    Proof Δ (OrdinaryCall.delivered k driver g i table F t w m u l A B c C D) := by
  have src := Proof.conjLeft old
  have reg := Proof.conjLeft (Proof.conjRight old)
  have done := resume src reg checked now credit₀ cmd le (.conjRight (.conjRight old))
  exact .conjIntro done (returnRows src reg (.conjLeft (.conjRight done)))

end Graded
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
