import TimeTravelZF.BoundarySupplyOrdinaryReturn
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


def joinedAgreement (ar : Term n)
    (left : Proof Δ (inBoard k u x)) (right : Proof Δ (inBoard k b y))
    (hit : Proof Δ (Return.same (Merge.output k u b q) x (Merge.image k u y))) :
    Proof Δ (Travel.Agreement.agrees (Paste.state k ar u b q) x (Merge.image k u y)) := by
  have len := (Paste.sizeEq (Δ := Δ) k ar u b q).symmEq
  have hx := replaceBound len (.refl _) (leftBound b q left)
  have hy := replaceBound len (.refl _) (rightBound u q right)
  have eq := changeMem (mapOne .leftCode (Prefix.Check.graphEq ar k (Merge.output k u b q))) hit
  have sym := Proof.conjLeft (Proof.conjRight (Ledger.Floyd.physicalAt
    (Paste.sizeEq (Δ := Δ) k ar u b q) (Paste.diagramEq k ar u b q)))
  exact .conjIntro hx (.conjIntro hy (.conjIntro eq (Ledger.Floyd.Symmetry.read sym eq)))

def changeAgreement (eq : Proof Δ (.eq t s)) (h : Proof Δ (Travel.Agreement.agrees s x y)) :
    Proof Δ (Travel.Agreement.agrees t x y) := by
  have tail := Proof.conjRight h
  have forward := Travel.Agreement.moveSame eq
    (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft tail) (.conjLeft (.conjRight tail))))
  have back := Travel.Agreement.moveSame eq
    (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft h) (.conjRight (.conjRight tail))))
  exact .conjIntro (.conjLeft forward) (.conjIntro (.conjLeft back)
    (.conjIntro (.conjRight (.conjRight forward)) (.conjRight (.conjRight back))))

def returnSlot (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (done : Proof Δ (receipt k driver g i t u l A B c C D f))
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
    (done : Proof Δ (receipt k driver g i t u l A B c C D f)) :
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
