import TimeTravelZF.BoundaryTableResumeStep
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

def travelLaw (k : Nat) (driver : Program 3) (g i table log ledger book dir vault shelf F X T R W M v L I J E P Q f : Term n) :=
  Formula.imp (running k driver g i table log ledger book dir vault shelf F X T R W M v L I J E P Q)
    (.imp (nonzeroTerm (Annotation.left T))
    (.imp (mem (Links.context R) (Exit.neg f))
    (.imp (.eq (inputAt k driver g i) (.unary returnCode (packet T R M)))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank F))
      (destination k driver g i table log ledger book dir vault shelf F T R W M v L I J E P Q f)))))

set_option maxHeartbeats 900000 in
def travelProof (k : Nat) (driver : Program 3) (g i table log ledger book dir vault shelf F X T R W M v L I J E P Q f : Term n) :
    Proof Δ (travelLaw k driver g i table log ledger book dir vault shelf F X T R W M v L I J E P Q f) := by
  let Ξ : List (Formula n) := (Internal.lower (here k driver g i).grade (Denials.rank F)) ::
    (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))) ::
    (mem (Links.context R) (Exit.neg f)) ::
    (nonzeroTerm (Annotation.left T)) ::
    (running k driver g i table log ledger book dir vault shelf F X T R W M v L I J E P Q) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (running k driver g i table log ledger book dir vault shelf F X T R W M v L I J E P Q) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have h1 : Proof Ξ (nonzeroTerm (Annotation.left T)) := .logical (.premise (.succ (.succ (.succ .zero))))
  have h2 : Proof Ξ (mem (Links.context R) (Exit.neg f)) := .logical (.premise (.succ (.succ .zero)))
  have h3 : Proof Ξ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))) := .logical (.premise (.succ .zero))
  have h4 : Proof Ξ (Internal.lower (here k driver g i).grade (Denials.rank F)) := .logical (.premise .zero)
  exact step h0 h1 h2 h3 h4

set_option maxRecDepth 5000 in
def travelInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (travelLaw k driver
      (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact travelProof k driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
