import TimeTravelZF.BoundaryTableResumeBoard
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Resume
open Track.Batch (packet)
variable {T Y Z : Term n}

def running (k : Nat) (driver : Program 3)
    (g i table log ledger book dir vault shelf f x t r w m u l A B c C D : Term n) :=
  let src := here k driver g i
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (current k (compile k driver) g i)
    (.conj (state k (header g).budget src.log table log ledger book dir vault shelf)
    (.conj (.eq B (.unary .succ A))
      (onPage k (header g).budget src.log src.board table log f x t r w m u l A B c C D))))

def destination (k : Nat) (driver : Program 3)
    (g i table log ledger book dir vault shelf F T R W M v L I J E P Q f : Term n) :=
  let z := Env.get book (indexOf R (Env.get dir (Links.number R)) f)
  Formula.conj (delivered k driver g i table F T W M v L I J E P Q)
    (.conj (ArchiveRows.access log ledger book dir vault shelf
      (Links.number R) f (childNote R f) (childRef R f))
      (running k driver g (.unary .succ i) table log ledger book dir vault shelf
        f (childValue T R f) (childNote R f) (childRef R f)
        (fst (snd (snd (fst z))))
        (snd (snd (snd (fst z))))
        (fst (fst (snd z)))
        (fst (snd (fst (snd z))))
        (snd (snd (fst (snd z))))
        (fst (fst (snd (snd z))))
        (snd (fst (snd (snd z))))
        (fst (snd (snd (snd z))))
        (snd (snd (snd (snd z))))))

def fromArmed (passed : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (all : Proof Δ (state k (header g).budget (here k driver g i).log table log ledger book dir vault shelf))
    (clock : Proof Δ (.eq J (.unary .succ I)))
    (parent : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (ask : Proof Δ (mem (Links.context R) (Exit.neg f)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F))) :
    Proof Δ (destination k driver g i table log ledger book dir vault shelf F T R W M v L I J E P Q f) := by
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft parent))
  have info := selectChild all hit ask
  have row := Proof.conjRight info
  have done := OrdinaryCall.fire parent passed now
    (cmd.eqTrans (decodeCall parent (.refl _))) le
  have next := resume parent clock (.conjRight row) done
  have trip := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight trip))
  have book' := rebase pages (Proof.conjLeft all)
  exact .conjIntro done (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjLeft done))
    (.conjIntro (.conjLeft (.conjRight trip))
      (.conjIntro (.conjIntro book' (.conjRight all)) (.conjIntro (.conjLeft row) next)))))

def step (old : Proof Δ (running k driver g i table log ledger book dir vault shelf F X T R W M v L I J E P Q))
    (nz : Proof Δ (nonzeroTerm (Annotation.left T)))
    (ask : Proof Δ (mem (Links.context R) (Exit.neg f)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F))) :
    Proof Δ (destination k driver g i table log ledger book dir vault shelf F T R W M v L I J E P Q f) := by
  have data := Proof.conjRight (Proof.conjRight old)
  have all := Proof.conjLeft data
  have page := Proof.conjRight (Proof.conjRight data)
  have parent := ordinary page nz
  exact fromArmed (.conjLeft old) (.conjLeft (.conjRight old)) all
    (.conjLeft (.conjRight data)) parent ask cmd le

end Resume
end PhysicalBook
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
