import TimeTravelZF.BoundarySupplyStageList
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

def event (k : Nat) (driver : Program 3) (g i table log pc F ctx o W deps ann kids R : Term n) :=
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) (.unary .succ (.unary .succ i)) g)
    (.conj (current k (compile k driver) g i)
    (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.conj (Ordinary.entry (here k driver g i).board (Travel.Funding.depth (cutCell F ctx o R)))
    (.conj (ChoiceBatch.switched k driver g (.unary .succ i) .zero)
      (newCall k driver g i table pc F o log W deps ctx ann kids)))))

def freeze (cut : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R))
    (old : Proof Δ (either k driver g i table log j f x t r w m u l A B c C D)) :
    let p := (here k driver g (.unary .succ (.unary .succ i))).log
    let log₁ := extendedLog k driver g i pc F o log W deps ctx ann kids
    Proof Δ (valid k (header g).budget p table log₁ j f x t r w m u l A B c C D) := by
  refine casesOf old ?_ ?_
  · have prior : Proof (valid k (header g).budget (here k driver g i).log table log
        j f x t r w m u l A B c C D :: Δ)
        (valid k (header g).budget (here k driver g i).log table log j f x t r w m u l A B c C D) :=
      .logical (.premise .zero)
    exact .conjIntro (.conjLeft prior) (growLog _
      (Saved.wait (PRA.under _ (.conjLeft cut)) (withinNext (withinNext (withinSelf i))) (.conjRight prior)))
  · let active := Formula.conj (.eq j (size log)) (.conj (.eq B (.unary .succ A))
      (armed k driver g i table log f x t r w m u l A B c C D))
    have fresh : Proof (active :: Δ) active := .logical (.premise .zero)
    have now := Proof.conjRight (PRA.under active cut)
    have tick := Proof.conjRight now
    have funds := Proof.conjRight tick
    have step := Proof.conjRight funds
    have saved := capture (.conjRight (.conjRight fresh)) (.conjLeft now) (.conjLeft tick)
      (.conjLeft funds) (.conjLeft step) (.conjRight step)
    have code := Dependencies.encode (.conjIntro (.conjLeft (.conjRight fresh)) saved)
    have num : Proof (active :: Δ) (.eq (Links.number (reference log F ctx ann kids)) (size log)) :=
      pairFields.left _ _
    have eq := (Proof.conjLeft fresh).eqTrans num.symmEq
    exact Dependencies.decode ((mapTwo (Dependencies.test k)
      (mapTwo .pairCode (mapTwo .pairCode (mapTwo .pairCode eq (.refl _)) (.refl _)) (.refl _))
      (.refl _)).eqTrans code)

def freezeAll (cut : Proof Δ (event k driver g i table log pc F ctx o W deps ann kids R))
    (all : Proof Δ (staged k driver g i table log book)) :
    let p := (here k driver g (.unary .succ (.unary .succ i))).log
    let log₁ := extendedLog k driver g i pc F o log W deps ctx ann kids
    Proof Δ (checked k (header g).budget p table log₁ book) := by
  let p := (here k driver g (.unary .succ (.unary .succ i))).log
  let log₁ := extendedLog k driver g i pc F o log W deps ctx ann kids
  refine Entries.build (.impIntro ?_)
  let idx := Inputs.witness (Entries.step (Dependencies.test k)) (size book)
    (pair book (Dependencies.context (header g).budget p table log₁))
  let U := Inputs.inRange book idx
  have eq := unpair (Δ := U :: Δ) (Env.get book idx)
  have hit := (Inputs.available (g := book) (i := idx) (Δ := U :: Δ) assumeEq).eqTrans
    (mapOne .succ eq.symmEq)
  have source := decode (Entries.get (PRA.under _ all) hit)
  exact (mapTwo (Dependencies.test k) eq.symmEq (.refl _)).eqTrans
    (Dependencies.encode (freeze (PRA.under _ cut) source))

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
