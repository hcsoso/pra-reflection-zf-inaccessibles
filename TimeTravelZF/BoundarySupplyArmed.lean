import TimeTravelZF.BoundarySupplyReturnCheck
import TimeTravelZF.BoundaryChoiceKeep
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


def armed (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D : Term n) :=
  Formula.conj (atStep k driver g i table log f x t r w m)
    (.conj (registration k driver g i t u l A B c C D) (.eq (Command.pointer u) .zero))

def fire (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request t f)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f))) :
    Proof Δ (delivered k driver g i table f t w m u l A B c C D) :=
  deliver (.conjLeft old) (.conjLeft (.conjRight old)) checked now cmd le (.conjRight (.conjRight old))

def retain (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h)) :
    Proof Δ (armed k driver g (.unary .succ i) table log f x t r w m u l A B c C D) := by
  let b := (here k driver g i).board
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := Command.draw now tick (Frame.paid (Ordinary.live ok)) plan
  have next := Proof.conjRight (.conjRight (.conjRight step))
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have advanced := link.pay.add .zero .zero .one (.binary (Machine.upperEdges k) (debit b) .zero)
  exact .conjIntro (drawStep (.conjLeft old) now tick ok)
    (.conjIntro (advanced.change (.conjLeft next) (.conjRight next)).give (.conjRight (.conjRight old)))

def retainPair (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (step : Proof Δ (ChoiceBatch.switched k driver g i a)) :
    Proof Δ (armed k driver g (.unary .succ i) table log f x t r w m u l A B c C D) :=
  .conjIntro (pairStep (.conjLeft old) step)
    (.conjIntro (ChoiceBatch.keepPair (.conjLeft (.conjRight old)) step) (.conjRight (.conjRight old)))

def retainLog (y : Term n) (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    Proof Δ (armed k driver g i table (Travel.snoc log y) f x t r w m u l A B c C D) :=
  .conjIntro (extendLog y (.conjLeft old)) (.conjRight old)

def newNote (k : Nat) (driver : Program 3) (g i pc l w deps : Term n) :=
  let N := (header g).budget
  let now := here k driver g (.unary .succ i)
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Prefix.Check.body k (Series.body k N now.log b .zero 1)
  let v := roof (time k N now.log b .zero 0) N (indices x)
  let mark := roof (time k N now.log b .zero 1) N (indices z)
  Annotation.encode x z x v mark u v pc l w deps

def newCall (k : Nat) (driver : Program 3) (g i table pc F l log w deps ctx ann kids : Term n) :=
  let N := (header g).budget
  let now := here k driver g (.unary .succ i)
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Series.body k N now.log b .zero 1
  let next := extendedLog k driver g i pc F l log w deps ctx ann kids
  let note := newNote k driver g i pc l w deps
  armed k driver g (.unary .succ (.unary .succ i)) table next F (Travel.denial x z (dest l pc w) deps)
    note (reference log F ctx ann kids) w (Env.obj w) u .zero
    (time k N now.log b .zero 0) (time k N now.log b .zero 1) N (indices x) (indices z)

def arm (log deps ctx ann kids : Term n)
    (now : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board
      (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver g i).board) (Env.obj w))) :
    Proof Δ (newCall k driver g i table pc F l log w deps ctx ann kids) := by
  have done := ChoiceBatch.prepare now tick choose (.refl _) funds
  have reg := Proof.conjLeft (.conjRight done)
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight reg))
  have paid := Proof.conjLeft (.conjRight (.conjRight (.conjRight done)))
  exact .conjIntro (issueAtCut log deps ctx ann kids now tick choose site funds env)
    (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link) (.conjLeft (.conjLeft paid)))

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
