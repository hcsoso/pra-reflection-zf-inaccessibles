import TimeTravelZF.BoundarySupplyCoverInsert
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

/-- Only the formula is supplied by the request. The index and all nine
additional fields of the saved call are read by primitive recursive terms. -/
def returnLaw (k : Nat) (driver : Program 3) (ledger g i table log book F X T R W M v L I J E P Q slots f : Term n) :=
  let z := Env.get book (indexOf R slots f)
  Formula.imp (Links.History.consistent ledger log)
    (.imp (running k driver g i table log book F X T R W M v L I J E P Q)
    (.imp (complete book T R slots)
    (.imp (mem (Links.context R) (neg f))
    (.imp (.eq (inputAt k driver g i) (.unary returnCode (packet T R M)))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank F))
      (.conj (delivered k driver g i table F T W M v L I J E P Q)
      (.conj (pointsTo log (Links.number R) f (childNote R f) (childRef R f))
      (.conj (Links.linked log (Links.number (childRef R f)) (Links.context (childRef R f))
          (notes (childRef R f)) (children (childRef R f)))
        (running k driver g (.unary .succ i) table log book f (childValue T R f)
          (childNote R f) (childRef R f) (fst (snd (snd (fst z))))
        (snd (snd (snd (fst z))))
        (fst (fst (snd z)))
        (fst (snd (fst (snd z))))
        (snd (snd (fst (snd z))))
        (fst (fst (snd (snd z))))
        (snd (fst (snd (snd z))))
        (fst (snd (snd (snd z))))
        (snd (snd (snd (snd z)))))))))))))

def returnLawProof (k : Nat) (driver : Program 3) (ledger g i table log book F X T R W M v L I J E P Q slots f : Term n) :
    Proof Δ (returnLaw k driver ledger g i table log book F X T R W M v L I J E P Q slots f) := by
  unfold returnLaw
  dsimp only
  repeat apply Proof.impIntro
  exact dispatch (ledger := ledger) (X := X) (a := indexOf R slots f)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ .zero))))
    (read (slots := slots) (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero))) assumeEq

def returnInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (returnLaw k driver
      (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
      (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact returnLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
